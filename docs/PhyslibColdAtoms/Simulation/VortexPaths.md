# Vortex paths and loops on a finite grid

Module `PhyslibColdAtoms.Simulation.VortexPaths`, source [`PhyslibColdAtoms/Simulation/VortexPaths.lean`](../../../PhyslibColdAtoms/Simulation/VortexPaths.lean).

## Overview

Retain the regular cells in which exactly two faces carry winding. Each such
cell contributes one directed segment from its negative face to its positive
face. Join two segments when their faces are paired by the grid. A face against
a discarded cell is exposed, just like one at the outer boundary.

Every segment belongs to exactly one open path or one closed loop. To see why,
extend a list of consecutive segments without repetitions as far as possible.
It can only meet itself at the ends, because a segment cannot have two
predecessors or two successors. Otherwise both ends lie on exposed faces.
All complete traversals of the same path agree, with the freedom to choose
a starting segment on a loop.

This describes the connections forced by the samples. It makes no choice
inside a cell with several entrances and gives no bound on motion missed
between samples.

## Key results

* `partition` and `Worldline.order` give disjoint supports and the order
  of traversal for any finite relation with at most one neighbour each way.
* `two_faces` and `decomposition` derive the oriented partition from the
  winding on the six faces of each retained cell.
* `region_decomposition` identifies the open ends on the boundary of a selection.
* `stationary_path` and `periodic_loop` give an open path and a loop.

### `PhyslibColdAtoms.Simulation.VortexPaths.Unbranched`

No segment has two distinct successors or two distinct predecessors.

```lean
def PhyslibColdAtoms.Simulation.VortexPaths.Unbranched.{u_1} {C : Type u_1} (R : C → C → Prop) : Prop
```

Definition:

```lean
def Unbranched (R : C → C → Prop) : Prop :=
  (∀ ⦃x y z⦄, R x y → R x z → y = z) ∧ (∀ ⦃x y z⦄, R y x → R z x → y = z)
```

### `PhyslibColdAtoms.Simulation.VortexPaths.Worldline`

An ordered list of distinct segments. Its last segment leads back to its first
or neither end admits a continuation. A loop lists its first segment only once.

```lean
def PhyslibColdAtoms.Simulation.VortexPaths.Worldline.{u_1} {C : Type u_1} (R : C → C → Prop)
  (l : List C) : Prop
```

Definition:

```lean
def Worldline (R : C → C → Prop) (l : List C) : Prop :=
  ∃ h : l ≠ [], l.Nodup ∧ l.IsChain R ∧
    (R (l.getLast h) (l.head h) ∨
      ((∀ x, ¬ R x (l.head h)) ∧ (∀ x, ¬ R (l.getLast h) x)))
```

### `PhyslibColdAtoms.Simulation.VortexPaths.components`

The sets of segments carried by complete paths and loops. A loop is counted
once, independently of where its list starts.

```lean
def PhyslibColdAtoms.Simulation.VortexPaths.components.{u_1} {C : Type u_1} (R : C → C → Prop) :
  Set (Set C)
```

Definition:

```lean
def components (R : C → C → Prop) : Set (Set C) :=
  {s | ∃ l, Worldline R l ∧ s = {x | x ∈ l}}
```

### `PhyslibColdAtoms.Simulation.VortexPaths.exists_worldline`

On a finite set with no branching, each segment lies on an open path or a loop.

```lean
theorem PhyslibColdAtoms.Simulation.VortexPaths.exists_worldline.{u_1} {C : Type u_1} {R : C → C → Prop}
  [Fintype C] (u : PhyslibColdAtoms.Simulation.VortexPaths.Unbranched R) (x : C) :
  ∃ l, x ∈ l ∧ PhyslibColdAtoms.Simulation.VortexPaths.Worldline R l
```

Hypotheses:

- `u : PhyslibColdAtoms.Simulation.VortexPaths.Unbranched R`

### `PhyslibColdAtoms.Simulation.VortexPaths.Worldline.adjacent`

A shared crossing cannot pass from a segment on the line to one outside it.

```lean
theorem PhyslibColdAtoms.Simulation.VortexPaths.Worldline.adjacent.{u_1} {C : Type u_1} {R : C → C → Prop}
  {l : List C} (w : PhyslibColdAtoms.Simulation.VortexPaths.Worldline R l)
  (u : PhyslibColdAtoms.Simulation.VortexPaths.Unbranched R) {a b : C} (hab : R a b) : a ∈ l ↔ b ∈ l
```

Hypotheses:

- `w : PhyslibColdAtoms.Simulation.VortexPaths.Worldline R l`
- `u : PhyslibColdAtoms.Simulation.VortexPaths.Unbranched R`
- `hab : R a b`

### `PhyslibColdAtoms.Simulation.VortexPaths.partition`

The supports of all paths and loops form a partition. In particular every
segment is used exactly once, and two lines that meet have the same support.

```lean
theorem PhyslibColdAtoms.Simulation.VortexPaths.partition.{u_1} {C : Type u_1} {R : C → C → Prop}
  [Fintype C] (u : PhyslibColdAtoms.Simulation.VortexPaths.Unbranched R) :
  Setoid.IsPartition (PhyslibColdAtoms.Simulation.VortexPaths.components R)
```

Hypotheses:

- `u : PhyslibColdAtoms.Simulation.VortexPaths.Unbranched R`

### `PhyslibColdAtoms.Simulation.VortexPaths.Worldline.order`

Two complete traversals sharing a segment agree in order. Only a loop
can have a different first segment, in which case the lists are cyclic rotations.

```lean
theorem PhyslibColdAtoms.Simulation.VortexPaths.Worldline.order.{u_1} {C : Type u_1} {R : C → C → Prop}
  {l m : List C} (u : PhyslibColdAtoms.Simulation.VortexPaths.Unbranched R)
  (w : PhyslibColdAtoms.Simulation.VortexPaths.Worldline R l)
  (v : PhyslibColdAtoms.Simulation.VortexPaths.Worldline R m) {x : C} (hl : x ∈ l) (hm : x ∈ m) :
  l = m ∨ l ~r m ∧ ∃ (ne : l ≠ []), R (l.getLast ne) (l.head ne)
```

Hypotheses:

- `u : PhyslibColdAtoms.Simulation.VortexPaths.Unbranched R`
- `w : PhyslibColdAtoms.Simulation.VortexPaths.Worldline R l`
- `v : PhyslibColdAtoms.Simulation.VortexPaths.Worldline R m`
- `hl : x ∈ l`
- `hm : x ∈ m`

### `PhyslibColdAtoms.Simulation.VortexPaths.Oriented`

The selected faces are exactly the negative and positive crossings in each cell.

```lean
def PhyslibColdAtoms.Simulation.VortexPaths.Oriented.{u_1} {C : Type u_1} (θ : C → Fin 8 → ℝ)
  (enter leave : C → Fin 6) : Prop
```

Definition:

```lean
def Oriented (θ : C → Fin 8 → ℝ) (enter leave : C → Fin 6) : Prop :=
  (∀ c i, outward (θ c) i = -1 ↔ i = enter c) ∧
  (∀ c i, outward (θ c) i = 1 ↔ i = leave c)
```

### `PhyslibColdAtoms.Simulation.VortexPaths.two_faces`

Two nonzero faces in a regular cell determine an entrance and an exit.

```lean
theorem PhyslibColdAtoms.Simulation.VortexPaths.two_faces {p : Fin 8 → ℝ}
  (h :
    ∀ (i : Fin 6),
      PhyslibColdAtoms.Simulation.VortexCell.Regular
        (p ∘ PhyslibColdAtoms.Simulation.VortexCell.face i))
  (two : {i | PhyslibColdAtoms.Simulation.VortexCell.outward p i ≠ 0}.card = 2) :
  (∃! i, PhyslibColdAtoms.Simulation.VortexCell.outward p i = -1) ∧
    ∃! i, PhyslibColdAtoms.Simulation.VortexCell.outward p i = 1
```

Hypotheses:

- `h : ∀ (i : Fin 6), PhyslibColdAtoms.Simulation.VortexCell.Regular (p ∘ PhyslibColdAtoms.Simulation.VortexCell.face i)`
- `two : {i | PhyslibColdAtoms.Simulation.VortexCell.outward p i ≠ 0}.card = 2`

### `PhyslibColdAtoms.Simulation.VortexPaths.Follows`

Two consecutive segments have the same shared face, seen from opposite cells.

```lean
def PhyslibColdAtoms.Simulation.VortexPaths.Follows.{u_1} {C : Type u_1}
  (mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C)
  (enter leave : C → Fin 6) (c d : C) : Prop
```

Definition:

```lean
def Follows (mate : Port C → Port C) (enter leave : C → Fin 6) (c d : C) : Prop :=
  mate (c, leave c) = (d, enter d)
```

### `PhyslibColdAtoms.Simulation.VortexPaths.unbranched`

Each cell label determines one entrance and one exit. A paired face can have
only one mate, in either direction.

```lean
theorem PhyslibColdAtoms.Simulation.VortexPaths.unbranched.{u_1} {C : Type u_1}
  {mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C}
  (h : Function.Involutive mate) (enter leave : C → Fin 6) :
  PhyslibColdAtoms.Simulation.VortexPaths.Unbranched
    (PhyslibColdAtoms.Simulation.VortexPaths.Follows mate enter leave)
```

Hypotheses:

- `h : Function.Involutive mate`

### `PhyslibColdAtoms.Simulation.VortexPaths.no_predecessor`

A segment lacks a predecessor exactly when its entrance is exposed.

```lean
theorem PhyslibColdAtoms.Simulation.VortexPaths.no_predecessor.{u_1} {C : Type u_1} {θ : C → Fin 8 → ℝ}
  {mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C}
  {enter leave : C → Fin 6} (g : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate)
  (o : PhyslibColdAtoms.Simulation.VortexPaths.Oriented θ enter leave) (c : C) :
  (∀ (d : C), ¬PhyslibColdAtoms.Simulation.VortexPaths.Follows mate enter leave d c) ↔
    mate (c, enter c) = (c, enter c)
```

Hypotheses:

- `g : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate`
- `o : PhyslibColdAtoms.Simulation.VortexPaths.Oriented θ enter leave`

### `PhyslibColdAtoms.Simulation.VortexPaths.no_successor`

A segment lacks a successor exactly when its exit is exposed.

```lean
theorem PhyslibColdAtoms.Simulation.VortexPaths.no_successor.{u_1} {C : Type u_1} {θ : C → Fin 8 → ℝ}
  {mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C}
  {enter leave : C → Fin 6} (g : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate)
  (o : PhyslibColdAtoms.Simulation.VortexPaths.Oriented θ enter leave) (c : C) :
  (∀ (d : C), ¬PhyslibColdAtoms.Simulation.VortexPaths.Follows mate enter leave c d) ↔
    mate (c, leave c) = (c, leave c)
```

Hypotheses:

- `g : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate`
- `o : PhyslibColdAtoms.Simulation.VortexPaths.Oriented θ enter leave`

### `PhyslibColdAtoms.Simulation.VortexPaths.worldline_iff`

The geometric form of the endpoint test. Both open ends are exposed. The two
copies of the closing face of a loop are paired.

```lean
theorem PhyslibColdAtoms.Simulation.VortexPaths.worldline_iff.{u_1} {C : Type u_1} {l : List C}
  {θ : C → Fin 8 → ℝ}
  {mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C}
  {enter leave : C → Fin 6} (g : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate)
  (o : PhyslibColdAtoms.Simulation.VortexPaths.Oriented θ enter leave) :
  PhyslibColdAtoms.Simulation.VortexPaths.Worldline
      (PhyslibColdAtoms.Simulation.VortexPaths.Follows mate enter leave) l ↔
    ∃ (h : l ≠ []),
      l.Nodup ∧
        List.IsChain (PhyslibColdAtoms.Simulation.VortexPaths.Follows mate enter leave) l ∧
          (PhyslibColdAtoms.Simulation.VortexPaths.Follows mate enter leave (l.getLast h)
              (l.head h) ∨
            mate (l.head h, enter (l.head h)) = (l.head h, enter (l.head h)) ∧
              mate (l.getLast h, leave (l.getLast h)) = (l.getLast h, leave (l.getLast h)))
```

Hypotheses:

- `g : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate`
- `o : PhyslibColdAtoms.Simulation.VortexPaths.Oriented θ enter leave`

### `PhyslibColdAtoms.Simulation.VortexPaths.decomposition`

On a finite grid of retained cells with exactly two crossings each, the
phase samples determine the orientation and the paths and loops partition the cells.
Use the face pairing of the retained region, fixing faces on the edge of a mask.

```lean
theorem PhyslibColdAtoms.Simulation.VortexPaths.decomposition.{u_1} {C : Type u_1} {θ : C → Fin 8 → ℝ}
  {mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C}
  [Fintype C] (g : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate)
  (two : ∀ (c : C), {i | PhyslibColdAtoms.Simulation.VortexCell.outward (θ c) i ≠ 0}.card = 2) :
  ∃ enter leave,
    PhyslibColdAtoms.Simulation.VortexPaths.Oriented θ enter leave ∧
      Setoid.IsPartition
        (PhyslibColdAtoms.Simulation.VortexPaths.components
          (PhyslibColdAtoms.Simulation.VortexPaths.Follows mate enter leave))
```

Hypotheses:

- `g : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate`
- `two : ∀ (c : C), {i | PhyslibColdAtoms.Simulation.VortexCell.outward (θ c) i ≠ 0}.card = 2`

### `PhyslibColdAtoms.Simulation.VortexPaths.region_decomposition`

In a finite selection with two crossings in each retained cell, the paths
and loops partition the selection. An open end lies on its boundary, even when
the removed neighbour was on the other side of a periodic identification.

```lean
theorem PhyslibColdAtoms.Simulation.VortexPaths.region_decomposition.{u_1} {C : Type u_1}
  {θ : C → Fin 8 → ℝ}
  {mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C}
  [DecidableEq C] (g : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate) (s : Finset C)
  (two : ∀ c ∈ s, {i | PhyslibColdAtoms.Simulation.VortexCell.outward (θ c) i ≠ 0}.card = 2) :
  ∃ enter leave,
    PhyslibColdAtoms.Simulation.VortexPaths.Oriented (fun c => θ ↑c) enter leave ∧
      Setoid.IsPartition
          (PhyslibColdAtoms.Simulation.VortexPaths.components
            (PhyslibColdAtoms.Simulation.VortexPaths.Follows
              (PhyslibColdAtoms.Simulation.VortexGrid.restrictMate mate s) enter leave)) ∧
        ∀ (c : ↥s),
          ((∀ (d : ↥s),
                ¬PhyslibColdAtoms.Simulation.VortexPaths.Follows
                    (PhyslibColdAtoms.Simulation.VortexGrid.restrictMate mate s) enter leave d c) ↔
              (↑c, enter c) ∈ PhyslibColdAtoms.Simulation.VortexGrid.boundary mate s) ∧
            ((∀ (d : ↥s),
                ¬PhyslibColdAtoms.Simulation.VortexPaths.Follows
                    (PhyslibColdAtoms.Simulation.VortexGrid.restrictMate mate s) enter leave c d) ↔
              (↑c, leave c) ∈ PhyslibColdAtoms.Simulation.VortexGrid.boundary mate s)
```

Hypotheses:

- `g : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate`
- `two : ∀ c ∈ s, {i | PhyslibColdAtoms.Simulation.VortexCell.outward (θ c) i ≠ 0}.card = 2`

### `PhyslibColdAtoms.Simulation.VortexPaths.stationary_path`

Two successive samples of a stationary positive vortex join in time order.
The two unpaired time faces are the open ends.

```lean
theorem PhyslibColdAtoms.Simulation.VortexPaths.stationary_path :
  (PhyslibColdAtoms.Simulation.VortexPaths.Oriented
      PhyslibColdAtoms.Simulation.VortexGrid.stationary (fun x => 4) fun x => 5) ∧
    PhyslibColdAtoms.Simulation.VortexPaths.Worldline
      (PhyslibColdAtoms.Simulation.VortexPaths.Follows PhyslibColdAtoms.Simulation.VortexGrid.seam
        (fun x => 4) fun x => 5)
      [false, true]
```

### `PhyslibColdAtoms.Simulation.VortexPaths.periodic_loop`

A periodic row can carry a closed loop winding once around space. Here
each entrance is on the negative x face and each exit on the positive one.

```lean
theorem PhyslibColdAtoms.Simulation.VortexPaths.periodic_loop :
  ∃ θ mate,
    PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate ∧
      (PhyslibColdAtoms.Simulation.VortexPaths.Oriented θ (fun x => 0) fun x => 1) ∧
        PhyslibColdAtoms.Simulation.VortexPaths.Worldline
            (PhyslibColdAtoms.Simulation.VortexPaths.Follows mate (fun x => 0) fun x => 1)
            [0, 1, 2] ∧
          PhyslibColdAtoms.Simulation.VortexPaths.Follows mate (fun x => 0) (fun x => 1) 2 0
```
