# Bell records for Rydberg pairs with loss

Module `PhyslibColdAtoms.Measurement.RydbergLoss`, source [`PhyslibColdAtoms/Measurement/RydbergLoss.lean`](../../../PhyslibColdAtoms/Measurement/RydbergLoss.lean).

## Overview

After setting the output labels, assign an absent atom to logical port
one at either site. Every trial contributes one pair of bits, even when
both atoms are absent. The retained population in rr during preparation
is a separate coherent error.

## Key results

* `all_trials` groups all nine local detection patterns into four cells.
* `local_iff` tests membership of the recorded table in the local polytope.
* `selection_control` gives a local recorded table for which the
  conditional table of surviving pairs violates CHSH.
* `strong_win` gives a uniform win floor under strong blockade.
  `demo_win` instantiates it with 98% survival and nonzero leakage.

## Hypotheses

Each atom survives independently with a fixed probability independent
of settings and ports. A survivor is discriminated perfectly. The binary
detector resolves a positive port-zero event or returns one. Independent
uniform settings are used to interpret game probabilities.

### `PhyslibColdAtoms.Rydberg.receiver`

A bright decision requires a surviving atom in port zero.

```lean
def PhyslibColdAtoms.Rydberg.receiver (η : ↑(Set.Icc 0 1)) : PhyslibQuantumMechanics.AtomicBell.Readout
```

Definition:

```lean
def receiver (η : Set.Icc (0 : ℝ) 1) : AtomicBell.Readout :=
  ⟨η.val, 0, η.property, by constructor <;> norm_num⟩
```

### `PhyslibColdAtoms.Rydberg.bit`

Any negative decision, including loss, returns true.

```lean
def PhyslibColdAtoms.Rydberg.bit (i : PhyslibQuantumMechanics.Bell.Click) : Bool
```

Definition:

```lean
def bit (i : Bell.Click) : Bool := decide (i ≠ some 0)
```

### `PhyslibColdAtoms.Rydberg.clicks`

Joint probabilities including the loss symbol on each arm.

```lean
def PhyslibColdAtoms.Rydberg.clicks (B : ℝ) (p q : ↑(Set.Icc 0 1)) (x y : Bool) :
  PhyslibQuantumMechanics.Bell.Click → PhyslibQuantumMechanics.Bell.Click → ℝ
```

Definition:

```lean
def clicks (x y : Bool) : Bell.Click → Bell.Click → ℝ :=
  Bell.lossyProb p.val q.val
    (prob B (if x then π / 2 else 0) (if y then 5 * π / 4 else 3 * π / 4))
```

### `PhyslibColdAtoms.Rydberg.table`

The two binary records at every setting.

```lean
def PhyslibColdAtoms.Rydberg.table (B : ℝ) (p q : ↑(Set.Icc 0 1)) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def table : Fine.Table := AtomicBell.recorded (receiver p) (receiver q) (target B)
```

### `PhyslibColdAtoms.Rydberg.all_trials`

Marginalising the physical outcomes with the local bit rule gives
the recorded table without conditioning on joint survival.

```lean
theorem PhyslibColdAtoms.Rydberg.all_trials (B : ℝ) (p q : ↑(Set.Icc 0 1)) (x y a b : Bool) :
  (∑ i,
      ∑ j,
        if PhyslibColdAtoms.Rydberg.bit i = a ∧ PhyslibColdAtoms.Rydberg.bit j = b then
          PhyslibColdAtoms.Rydberg.clicks B p q x y i j
        else 0) =
    PhyslibColdAtoms.Rydberg.table B p q x y a b
```

### `PhyslibColdAtoms.Rydberg.valid`

```lean
theorem PhyslibColdAtoms.Rydberg.valid (B : ℝ) (p q : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibColdAtoms.Rydberg.table B p q)
```

### `PhyslibColdAtoms.Rydberg.noSignalling`

```lean
theorem PhyslibColdAtoms.Rydberg.noSignalling (B : ℝ) (p q : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibColdAtoms.Rydberg.table B p q)
```

### `PhyslibColdAtoms.Rydberg.corr`

The double miss contributes to every correlation, even when the
survivor marginals are fair.

```lean
theorem PhyslibColdAtoms.Rydberg.corr (B : ℝ) (p q : ↑(Set.Icc 0 1)) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibColdAtoms.Rydberg.table B p q) x y =
    (1 - ↑p) * (1 - ↑q) + ↑p * ↑q * PhyslibColdAtoms.Rydberg.target B x y
```

### `PhyslibColdAtoms.Rydberg.score`

```lean
theorem PhyslibColdAtoms.Rydberg.score (B : ℝ) (p q : ↑(Set.Icc 0 1)) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score (PhyslibColdAtoms.Rydberg.table B p q) x y =
    2 * (1 - ↑p) * (1 - ↑q) +
      if (x || y) = true then 0 else 2 * √2 * ↑p * ↑q * PhyslibColdAtoms.Rydberg.visibility B
```

### `PhyslibColdAtoms.Rydberg.local_iff`

Sharp locality criterion for the whole table with possibly
different survival probabilities at the two stations.

```lean
theorem PhyslibColdAtoms.Rydberg.local_iff (B : ℝ) (p q : ↑(Set.Icc 0 1)) :
  PhyslibColdAtoms.Rydberg.table B p q ∈ PhyslibQuantumMechanics.Fine.localPolytope ↔
    (1 - ↑p) * (1 - ↑q) + √2 * ↑p * ↑q * PhyslibColdAtoms.Rydberg.visibility B ≤ 1
```

### `PhyslibColdAtoms.Rydberg.threshold`

The symmetric critical survival, including equality and zero
survival on the local side of the boundary.

```lean
theorem PhyslibColdAtoms.Rydberg.threshold (B : ℝ) (p : ↑(Set.Icc 0 1)) :
  PhyslibColdAtoms.Rydberg.table B p p ∉ PhyslibQuantumMechanics.Fine.localPolytope ↔
    2 / (1 + √2 * PhyslibColdAtoms.Rydberg.visibility B) < ↑p
```

### `PhyslibColdAtoms.Rydberg.selected`

Restrict to trials with two surviving atoms and renormalise at
each setting. This table is used only for the comparison below.

```lean
def PhyslibColdAtoms.Rydberg.selected (B : ℝ) (p q : ↑(Set.Icc 0 1)) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def selected : Fine.Table := fun x y a b =>
  clicks B p q x y (some (if a then 1 else 0)) (some (if b then 1 else 0)) /
  (∑ i, ∑ j, clicks B p q x y (some i) (some j))
```

### `PhyslibColdAtoms.Rydberg.survival_mass`

```lean
theorem PhyslibColdAtoms.Rydberg.survival_mass (B : ℝ) (p q : ↑(Set.Icc 0 1)) (x y : Bool) :
  ∑ i, ∑ j, PhyslibColdAtoms.Rydberg.clicks B p q x y (some i) (some j) = ↑p * ↑q
```

### `PhyslibColdAtoms.Rydberg.selected_eq`

The survival cut cancels independent loss from every probability.

```lean
theorem PhyslibColdAtoms.Rydberg.selected_eq (B : ℝ) (p q : ↑(Set.Icc 0 1)) (hp : 0 < ↑p) (hq : 0 < ↑q) :
  PhyslibColdAtoms.Rydberg.selected B p q = PhyslibColdAtoms.Rydberg.ports B
```

Hypotheses:

- `hp : 0 < ↑p`
- `hq : 0 < ↑q`

### `PhyslibColdAtoms.Rydberg.selection_control`

At 80% survival per atom the all-trial table is local, although
the retained 64% of trials reproduce the ideal quantum table.

```lean
theorem PhyslibColdAtoms.Rydberg.selection_control :
  have r := ⟨4 / 5, ⋯⟩;
  PhyslibColdAtoms.Rydberg.table (√3) r r ∈ PhyslibQuantumMechanics.Fine.localPolytope ∧
    PhyslibColdAtoms.Rydberg.selected (√3) r r = PhyslibQuantumMechanics.Circuit.ideal ∧
      PhyslibColdAtoms.Rydberg.selected (√3) r r ∉ PhyslibQuantumMechanics.Fine.localPolytope
```

### `PhyslibColdAtoms.Rydberg.strong_win`

Either sign of the interaction is allowed. A fixed 98% lower
bound on each survival suffices for the stated uniform win floor.

```lean
theorem PhyslibColdAtoms.Rydberg.strong_win (B : ℝ) (p q : ↑(Set.Icc 0 1)) (h : 10 ≤ |B|)
  (hp : 98 / 100 ≤ ↑p) (hq : 98 / 100 ≤ ↑q) :
  81 / 100 ≤
    PhyslibQuantumMechanics.CHSH.Settings.uniform.game (PhyslibColdAtoms.Rydberg.table B p q)
```

Hypotheses:

- `h : 10 ≤ |B|`
- `hp : 98 / 100 ≤ ↑p`
- `hq : 98 / 100 ≤ ↑q`

### `PhyslibColdAtoms.Rydberg.efficiency`

Both atoms survive with probability 98% independently.

```lean
def PhyslibColdAtoms.Rydberg.efficiency : ↑(Set.Icc 0 1)
```

Definition:

```lean
def efficiency : Set.Icc (0 : ℝ) 1 := ⟨98 / 100, by constructor <;> norm_num⟩
```

### `PhyslibColdAtoms.Rydberg.demo`

A finite interaction, nonzero double excitation and imperfect survival.

```lean
def PhyslibColdAtoms.Rydberg.demo : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def demo : Fine.Table := table (√120) efficiency efficiency
```

### `PhyslibColdAtoms.Rydberg.demo_valid`

```lean
theorem PhyslibColdAtoms.Rydberg.demo_valid :
  PhyslibQuantumMechanics.Fine.Valid PhyslibColdAtoms.Rydberg.demo
```

### `PhyslibColdAtoms.Rydberg.demo_win`

```lean
theorem PhyslibColdAtoms.Rydberg.demo_win :
  81 / 100 ≤ PhyslibQuantumMechanics.CHSH.Settings.uniform.game PhyslibColdAtoms.Rydberg.demo
```
