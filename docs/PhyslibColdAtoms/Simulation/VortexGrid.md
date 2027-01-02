# Conservation of vortex winding on a spacetime grid

Module `PhyslibColdAtoms.Simulation.VortexGrid`, source [`PhyslibColdAtoms/Simulation/VortexGrid.lean`](../../../PhyslibColdAtoms/Simulation/VortexGrid.lean).

## Overview

Each cell has six outward faces. Pair the two copies of every shared face, including
periodic identifications, and leave exterior faces fixed. Neighbours traverse their
common square in opposite directions. Their corner phases must agree up to whole
turns, and all edges must avoid half turns.

For any finite selection of cells, shared faces internal to the selection cancel.
Faces against excluded cells count towards the boundary, including the walls of
holes in a mask. With no net winding through the sides of a time slab, the signed
winding on its two time slices agrees when both are oriented forwards in time.
These statements concern sampled winding. They leave the pairing of crossings
within a cell with several entrances undetermined.

## Key results

* `Glued.opposite` proves that adjacent cells measure opposite outward windings.
* `Glued.restrict`, `restrictMate_fixed_iff` identify the exposed faces
  of a selection.
* `Glued.region_sum`, `Glued.boundary_sum` give zero signed boundary sum.
* `Glued.time_slices` preserves signed winding on slabs with zero net side flux.
* `stationary_glued` exhibits two successive cells sharing a face with unit winding.

### `PhyslibColdAtoms.Simulation.VortexGrid.Port`

A face as seen from one incident cell. The face index uses the order of `VortexCell.face`.

```lean
abbrev PhyslibColdAtoms.Simulation.VortexGrid.Port.{u_1} (C : Type u_1) : Type u_1
```

Definition:

```lean
abbrev Port (C : Type*) := C × Fin 6
```

### `PhyslibColdAtoms.Simulation.VortexGrid.samples`

Read the corner phases around a face in its outward orientation.

```lean
def PhyslibColdAtoms.Simulation.VortexGrid.samples.{u_1} {C : Type u_1} (θ : C → Fin 8 → ℝ)
  (p : PhyslibColdAtoms.Simulation.VortexGrid.Port C) : Fin 4 → ℝ
```

Definition:

```lean
def samples (θ : C → Fin 8 → ℝ) (p : Port C) : Fin 4 → ℝ := θ p.1 ∘ face p.2
```

### `PhyslibColdAtoms.Simulation.VortexGrid.charge`

Outward winding in turns at a given cell face.

```lean
def PhyslibColdAtoms.Simulation.VortexGrid.charge.{u_1} {C : Type u_1} (θ : C → Fin 8 → ℝ)
  (p : PhyslibColdAtoms.Simulation.VortexGrid.Port C) : ℤ
```

Definition:

```lean
noncomputable def charge (θ : C → Fin 8 → ℝ) (p : Port C) : ℤ := outward (θ p.1) p.2
```

### `PhyslibColdAtoms.Simulation.VortexGrid.reverseFace`

Walk a face backwards from the same initial corner. This is the identification
between opposite faces of consecutive axis-aligned cells.

```lean
def PhyslibColdAtoms.Simulation.VortexGrid.reverseFace : Fin 4 → Fin 4
```

Definition:

```lean
def reverseFace : Fin 4 → Fin 4 := ![0, 3, 2, 1]
```

### `PhyslibColdAtoms.Simulation.VortexGrid.winding_reverse`

Reversing the orientation of a regular face negates its winding.

```lean
theorem PhyslibColdAtoms.Simulation.VortexGrid.winding_reverse {p : Fin 4 → ℝ}
  (h : PhyslibColdAtoms.Simulation.VortexCell.Regular p) :
  PhyslibColdAtoms.Simulation.VortexCell.winding
      (p ∘ PhyslibColdAtoms.Simulation.VortexGrid.reverseFace) =
    -PhyslibColdAtoms.Simulation.VortexCell.winding p
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.VortexCell.Regular p`

### `PhyslibColdAtoms.Simulation.VortexGrid.Glued`

A grid of regular cells. The involution `mate` pairs shared faces and fixes
exterior faces. Paired samples may use different representatives of each phase.

```lean
structure PhyslibColdAtoms.Simulation.VortexGrid.Glued.{u_1} {C : Type u_1} (θ : C → Fin 8 → ℝ)
  (mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C) :
  Prop
```

Definition:

```lean
structure Glued (θ : C → Fin 8 → ℝ) (mate : Port C → Port C) : Prop where
  regular : ∀ c i, Regular (θ c ∘ face i)
  involutive : Function.Involutive mate
  shared : ∀ p, mate p ≠ p → ∃ k : Fin 4 → ℤ,
    samples θ (mate p) = fun i => samples θ p (reverseFace i) + k i
```

### `PhyslibColdAtoms.Simulation.VortexGrid.Glued.opposite`

Shared corner phases force shared faces to carry opposite outward windings.

```lean
theorem PhyslibColdAtoms.Simulation.VortexGrid.Glued.opposite.{u_1} {C : Type u_1} {θ : C → Fin 8 → ℝ}
  {mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C}
  (h : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate)
  {p : PhyslibColdAtoms.Simulation.VortexGrid.Port C} (hp : mate p ≠ p) :
  PhyslibColdAtoms.Simulation.VortexGrid.charge θ (mate p) =
    -PhyslibColdAtoms.Simulation.VortexGrid.charge θ p
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate`
- `hp : mate p ≠ p`

### `PhyslibColdAtoms.Simulation.VortexGrid.liftPort`

View the face of a selected cell in the original grid.

```lean
def PhyslibColdAtoms.Simulation.VortexGrid.liftPort.{u_1} {C : Type u_1} {s : Finset C}
  (p : PhyslibColdAtoms.Simulation.VortexGrid.Port ↥s) :
  PhyslibColdAtoms.Simulation.VortexGrid.Port C
```

Definition:

```lean
def liftPort {s : Finset C} (p : Port ↥s) : Port C := (p.1.val, p.2)
```

### `PhyslibColdAtoms.Simulation.VortexGrid.liftPort_injective`

Passing to the original grid keeps selected faces distinct.

```lean
theorem PhyslibColdAtoms.Simulation.VortexGrid.liftPort_injective.{u_1} {C : Type u_1} {s : Finset C} :
  Function.Injective PhyslibColdAtoms.Simulation.VortexGrid.liftPort
```

### `PhyslibColdAtoms.Simulation.VortexGrid.boundary`

Faces exposed by a finite selection of cells. A partner outside the selection
makes a face exposed even when it lies inside the full grid.

```lean
def PhyslibColdAtoms.Simulation.VortexGrid.boundary.{u_1} {C : Type u_1} [DecidableEq C]
  (mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C)
  (s : Finset C) : Finset (PhyslibColdAtoms.Simulation.VortexGrid.Port C)
```

Definition:

```lean
def boundary (mate : Port C → Port C) (s : Finset C) : Finset (Port C) :=
  {p ∈ s ×ˢ (univ : Finset (Fin 6)) | mate p = p ∨ (mate p).1 ∉ s}
```

### `PhyslibColdAtoms.Simulation.VortexGrid.restrictMate`

Restrict a pairing to the selected cells. A face whose partner has been
removed becomes an exterior face, even when it originally crossed a periodic seam.

```lean
def PhyslibColdAtoms.Simulation.VortexGrid.restrictMate.{u_1} {C : Type u_1} [DecidableEq C]
  (mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C)
  (s : Finset C) (p : PhyslibColdAtoms.Simulation.VortexGrid.Port ↥s) :
  PhyslibColdAtoms.Simulation.VortexGrid.Port ↥s
```

Definition:

```lean
def restrictMate (mate : Port C → Port C) (s : Finset C) (p : Port ↥s) : Port ↥s :=
  if h : (mate (liftPort p)).1 ∈ s then
    (⟨(mate (liftPort p)).1, h⟩, (mate (liftPort p)).2)
  else p
```

### `PhyslibColdAtoms.Simulation.VortexGrid.lift_restrictMate`

The restricted partner in the coordinates of the full grid.

```lean
theorem PhyslibColdAtoms.Simulation.VortexGrid.lift_restrictMate.{u_1} {C : Type u_1}
  {mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C}
  [DecidableEq C] {s : Finset C} (p : PhyslibColdAtoms.Simulation.VortexGrid.Port ↥s) :
  PhyslibColdAtoms.Simulation.VortexGrid.liftPort
      (PhyslibColdAtoms.Simulation.VortexGrid.restrictMate mate s p) =
    if (mate (PhyslibColdAtoms.Simulation.VortexGrid.liftPort p)).1 ∈ s then
      mate (PhyslibColdAtoms.Simulation.VortexGrid.liftPort p)
    else PhyslibColdAtoms.Simulation.VortexGrid.liftPort p
```

### `PhyslibColdAtoms.Simulation.VortexGrid.restrictMate_fixed_iff`

Fixed points of the restricted pairing are exactly the boundary of the selection.

```lean
theorem PhyslibColdAtoms.Simulation.VortexGrid.restrictMate_fixed_iff.{u_1} {C : Type u_1}
  {mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C}
  [DecidableEq C] {s : Finset C} (p : PhyslibColdAtoms.Simulation.VortexGrid.Port ↥s) :
  PhyslibColdAtoms.Simulation.VortexGrid.restrictMate mate s p = p ↔
    PhyslibColdAtoms.Simulation.VortexGrid.liftPort p ∈
      PhyslibColdAtoms.Simulation.VortexGrid.boundary mate s
```

### `PhyslibColdAtoms.Simulation.VortexGrid.Glued.restrict`

Restriction to any finite selection preserves regularity and consistent gluing.
The selected cells can therefore be used directly as a finite grid.

```lean
theorem PhyslibColdAtoms.Simulation.VortexGrid.Glued.restrict.{u_1} {C : Type u_1} {θ : C → Fin 8 → ℝ}
  {mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C}
  [DecidableEq C] (h : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate) (s : Finset C) :
  PhyslibColdAtoms.Simulation.VortexGrid.Glued (fun c => θ ↑c)
    (PhyslibColdAtoms.Simulation.VortexGrid.restrictMate mate s)
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate`

### `PhyslibColdAtoms.Simulation.VortexGrid.Glued.region_sum`

Signed winding sums to zero on the boundary of any finite selection of cells.
No connectedness is required. Periodic pairs internal to the selection also cancel.

```lean
theorem PhyslibColdAtoms.Simulation.VortexGrid.Glued.region_sum.{u_1} {C : Type u_1} {θ : C → Fin 8 → ℝ}
  {mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C}
  [DecidableEq C] (h : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate) (s : Finset C) :
  ∑ p ∈ PhyslibColdAtoms.Simulation.VortexGrid.boundary mate s,
      PhyslibColdAtoms.Simulation.VortexGrid.charge θ p =
    0
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate`

### `PhyslibColdAtoms.Simulation.VortexGrid.Glued.boundary_sum`

In the full finite grid only unpaired faces contribute to the boundary.

```lean
theorem PhyslibColdAtoms.Simulation.VortexGrid.Glued.boundary_sum.{u_1} {C : Type u_1} {θ : C → Fin 8 → ℝ}
  {mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C}
  [DecidableEq C] [Fintype C] (h : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate) :
  ∑ p with mate p = p, PhyslibColdAtoms.Simulation.VortexGrid.charge θ p = 0
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate`

### `PhyslibColdAtoms.Simulation.VortexGrid.Glued.region_balance`

The boundary has as many entrances as exits, counting each crossing once.

```lean
theorem PhyslibColdAtoms.Simulation.VortexGrid.Glued.region_balance.{u_1} {C : Type u_1} {θ : C → Fin 8 → ℝ}
  {mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C}
  [DecidableEq C] (h : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate) (s : Finset C) :
  {p ∈ PhyslibColdAtoms.Simulation.VortexGrid.boundary mate s |
        PhyslibColdAtoms.Simulation.VortexGrid.charge θ p = -1}.card =
    {p ∈ PhyslibColdAtoms.Simulation.VortexGrid.boundary mate s |
        PhyslibColdAtoms.Simulation.VortexGrid.charge θ p = 1}.card
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate`

### `PhyslibColdAtoms.Simulation.VortexGrid.Glued.time_slices`

If the net flux through the spatial sides is zero, the outgoing time faces
have the same total winding as the incoming time faces oriented forwards.
For a slab these are the final and initial slices respectively. In a mask, all
exposed time faces count, including those next to a missing time step.

```lean
theorem PhyslibColdAtoms.Simulation.VortexGrid.Glued.time_slices.{u_1} {C : Type u_1} {θ : C → Fin 8 → ℝ}
  {mate :
    PhyslibColdAtoms.Simulation.VortexGrid.Port C → PhyslibColdAtoms.Simulation.VortexGrid.Port C}
  [DecidableEq C] (h : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate) (s : Finset C)
  (hsides :
    ∑ p ∈ PhyslibColdAtoms.Simulation.VortexGrid.boundary mate s with p.2 ≠ 4 ∧ p.2 ≠ 5,
        PhyslibColdAtoms.Simulation.VortexGrid.charge θ p =
      0) :
  ∑ p ∈ PhyslibColdAtoms.Simulation.VortexGrid.boundary mate s with p.2 = 5,
      PhyslibColdAtoms.Simulation.VortexGrid.charge θ p =
    -∑ p ∈ PhyslibColdAtoms.Simulation.VortexGrid.boundary mate s with p.2 = 4,
        PhyslibColdAtoms.Simulation.VortexGrid.charge θ p
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.VortexGrid.Glued θ mate`
- `hsides : ∑ p ∈ PhyslibColdAtoms.Simulation.VortexGrid.boundary mate s with p.2 ≠ 4 ∧ p.2 ≠ 5, PhyslibColdAtoms.Simulation.VortexGrid.charge θ p = 0`

### `PhyslibColdAtoms.Simulation.VortexGrid.stationary`

A stationary positive vortex sampled over two time steps, with `false` first.

```lean
def PhyslibColdAtoms.Simulation.VortexGrid.stationary : Bool → Fin 8 → ℝ
```

Definition:

```lean
noncomputable def stationary (_ : Bool) : Fin 8 → ℝ :=
  ![0, 1/4, -1/4, 1/2, 0, 1/4, -1/4, 1/2]
```

### `PhyslibColdAtoms.Simulation.VortexGrid.seam`

Join the upper time face of the first cell to the lower time face of the second.

```lean
def PhyslibColdAtoms.Simulation.VortexGrid.seam :
  PhyslibColdAtoms.Simulation.VortexGrid.Port Bool →
    PhyslibColdAtoms.Simulation.VortexGrid.Port Bool
```

Definition:

```lean
def seam : Port Bool → Port Bool := Equiv.swap (false, 5) (true, 4)
```

### `PhyslibColdAtoms.Simulation.VortexGrid.stationary_outward`

Each cell has one entrance at its earlier time and one exit at its later time.

```lean
theorem PhyslibColdAtoms.Simulation.VortexGrid.stationary_outward (c : Bool) :
  PhyslibColdAtoms.Simulation.VortexCell.outward
      (PhyslibColdAtoms.Simulation.VortexGrid.stationary c) =
    ![0, 0, 0, 0, -1, 1]
```

### `PhyslibColdAtoms.Simulation.VortexGrid.stationary_glued`

The two stationary cells agree across their intermediate time slice.

```lean
theorem PhyslibColdAtoms.Simulation.VortexGrid.stationary_glued :
  PhyslibColdAtoms.Simulation.VortexGrid.Glued PhyslibColdAtoms.Simulation.VortexGrid.stationary
    PhyslibColdAtoms.Simulation.VortexGrid.seam
```
