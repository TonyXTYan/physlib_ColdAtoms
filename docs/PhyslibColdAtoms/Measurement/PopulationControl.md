# A spurious violation from selecting local atom counts

Module `PhyslibColdAtoms.Measurement.PopulationControl`, source [`PhyslibColdAtoms/Measurement/PopulationControl.lean`](../../../PhyslibColdAtoms/Measurement/PopulationControl.lean).

## Overview

Alice receives one or two atoms with equal probability. Bob always
receives one. A second independent fair bit sets their common output
sign. Bob reverses it on his second setting if the source sent two atoms
to Alice. The source fixes both local response plans before the settings.

Alice then keeps just the one-atom trials on her first setting and just
the two-atom trials on her second. Each setting pair has retention one
half. Every output marginal after selection is fair.

## Key results

* `before_local` proves locality if either filter is fixed in advance.
* `after_eq` gives the Popescu–Rohrlich table if Alice switches the
  filter according to her setting.
* `failure` contrasts the local unfiltered source with the selected
  score of four. Equal retention and no signalling both miss the bias.

### `PhyslibColdAtoms.PopulationBell.Selection.source`

The first bit determines Alice's count. The second flips both outputs.

```lean
def PhyslibColdAtoms.PopulationBell.Selection.source :
  PhyslibColdAtoms.PopulationBell.Source (Bool × Bool)
```

Definition:

```lean
def source : Source (Bool × Bool) where
  left i := if i.1 then 2 else 1
  right _ := 1
  weight _ := 1 / 4
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_prod_type]
```

### `PhyslibColdAtoms.PopulationBell.Selection.plan`

Bob's second answer can depend on a shared source bit. Neither
answer uses the remote setting.

```lean
def PhyslibColdAtoms.PopulationBell.Selection.plan (i : Bool × Bool) : PhyslibQuantumMechanics.Fine.Plan
```

Definition:

```lean
def plan (i : Bool × Bool) : Plan := ((i.2, i.2), (i.2, i.2 ^^ i.1))
```

### `PhyslibColdAtoms.PopulationBell.Selection.keep`

A local population filter at Alice.

```lean
def PhyslibColdAtoms.PopulationBell.Selection.keep (t : Bool) (n _m : ℕ) : Bool
```

Definition:

```lean
def keep (t : Bool) (n _m : ℕ) : Bool := n == (if t then 2 else 1)
```

### `PhyslibColdAtoms.PopulationBell.Selection.retention`

```lean
theorem PhyslibColdAtoms.PopulationBell.Selection.retention (t : Bool) :
  PhyslibColdAtoms.PopulationBell.Selection.source.mass
      (PhyslibColdAtoms.PopulationBell.Selection.keep t) =
    1 / 2
```

### `PhyslibColdAtoms.PopulationBell.Selection.before`

Apply the same filter at all four setting pairs.

```lean
def PhyslibColdAtoms.PopulationBell.Selection.before (t : Bool) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def before (t : Bool) : Table :=
  (source.herald (keep t) (by rw [retention]; norm_num)).mix (deterministic ∘ plan)
```

### `PhyslibColdAtoms.PopulationBell.Selection.before_local`

```lean
theorem PhyslibColdAtoms.PopulationBell.Selection.before_local (t : Bool) :
  PhyslibColdAtoms.PopulationBell.Selection.before t ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

### `PhyslibColdAtoms.PopulationBell.Selection.after`

Postselection replaces the filter when Alice changes setting.

```lean
def PhyslibColdAtoms.PopulationBell.Selection.after : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def after : Table := fun x y => before x x y
```

### `PhyslibColdAtoms.PopulationBell.Selection.after_eq`

```lean
theorem PhyslibColdAtoms.PopulationBell.Selection.after_eq :
  PhyslibColdAtoms.PopulationBell.Selection.after = PhyslibQuantumMechanics.Fine.pr
```

### `PhyslibColdAtoms.PopulationBell.Selection.failure`

```lean
theorem PhyslibColdAtoms.PopulationBell.Selection.failure :
  PhyslibColdAtoms.PopulationBell.Selection.source.mix
        (PhyslibQuantumMechanics.Fine.deterministic ∘
          PhyslibColdAtoms.PopulationBell.Selection.plan) ∈
      PhyslibQuantumMechanics.Fine.localPolytope ∧
    PhyslibQuantumMechanics.Fine.Valid PhyslibColdAtoms.PopulationBell.Selection.after ∧
      PhyslibQuantumMechanics.Fine.NoSignalling PhyslibColdAtoms.PopulationBell.Selection.after ∧
        PhyslibQuantumMechanics.Fine.score PhyslibColdAtoms.PopulationBell.Selection.after false
              false =
            4 ∧
          ¬PhyslibQuantumMechanics.Fine.HasJoint PhyslibColdAtoms.PopulationBell.Selection.after
```
