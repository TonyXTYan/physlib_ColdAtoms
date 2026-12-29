# Two populations with incompatible optimal angles

Module `PhyslibColdAtoms.Measurement.PopulationFringe`, source [`PhyslibColdAtoms/Measurement/PopulationFringe.lean`](../../../PhyslibColdAtoms/Measurement/PopulationFringe.lean).

## Overview

With equal probability each station receives n atoms or each receives
5n atoms. Both sectors have ideal coherence and zero phase offset.
The same four single-atom angles therefore give accumulated phases
differing by a factor of five.

## Key results

* `cancellation` shows that the optimal angles for n give completely
  uniform noise after averaging over the two sectors.
* `fixed_lt` proves a stronger obstruction. No four fixed angles attain
  the quantum bound, for any orientation of the inequality.
* `adapted_ideal` recovers the full ideal table using local counts.
* `two_and_ten` specialises the comparison to two and ten atoms per site.

The cancellation concerns one specific choice of angles. A smaller
violation at other fixed angles is compatible with the strict bound.

### `PhyslibColdAtoms.PopulationBell.pair`

Equal mixture of the two population pairs (n,n) and (5n,5n).

```lean
def PhyslibColdAtoms.PopulationBell.pair (n : ℕ) : PhyslibColdAtoms.PopulationBell.Source Bool
```

Definition:

```lean
def pair (n : ℕ) : Source Bool where
  left i := if i then 5 * n else n
  right i := if i then 5 * n else n
  weight _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num
```

### `PhyslibColdAtoms.PopulationBell.fixed`

A common choice of two angles on each side, irrespective of the count.

```lean
def PhyslibColdAtoms.PopulationBell.fixed (n : ℕ) (A B : Bool → ℝ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def fixed (n : ℕ) (A B : Bool → ℝ) : Table :=
  (pair n).blind ((pair n).clouds (fun _ => 1) 0) A B
```

### `PhyslibColdAtoms.PopulationBell.cancellation`

A fourfold increase in accumulated phase adds an odd multiple
of π at these nominal settings. Opposite fringes cancel cell by cell.

```lean
theorem PhyslibColdAtoms.PopulationBell.cancellation {n : ℕ} (hn : 0 < n) :
  PhyslibColdAtoms.PopulationBell.fixed n (PhyslibColdAtoms.CondensateBell.alice n)
      (PhyslibColdAtoms.CondensateBell.bob n 0) =
    PhyslibQuantumMechanics.Fine.isotropic 0
```

Hypotheses:

- `hn : 0 < n`

### `PhyslibColdAtoms.PopulationBell.fixed_lt`

The two sectors cannot both maximise the same signed expression.
This rules out exact saturation even if the fixed angles are retuned.

```lean
theorem PhyslibColdAtoms.PopulationBell.fixed_lt {n : ℕ} (hn : 0 < n) (A B : Bool → ℝ) (x y : Bool) :
  |PhyslibQuantumMechanics.Fine.score (PhyslibColdAtoms.PopulationBell.fixed n A B) x y| < 2 * √2
```

Hypotheses:

- `hn : 0 < n`

### `PhyslibColdAtoms.PopulationBell.adapted_ideal`

No heralding or rejection is required to recover the ideal table.

```lean
theorem PhyslibColdAtoms.PopulationBell.adapted_ideal {n : ℕ} (hn : 0 < n) :
  (PhyslibColdAtoms.PopulationBell.pair n).tuned (fun x => 1) 0 =
    PhyslibQuantumMechanics.Circuit.ideal
```

Hypotheses:

- `hn : 0 < n`

### `PhyslibColdAtoms.PopulationBell.comparison`

```lean
theorem PhyslibColdAtoms.PopulationBell.comparison {n : ℕ} (hn : 0 < n) :
  PhyslibColdAtoms.PopulationBell.fixed n (PhyslibColdAtoms.CondensateBell.alice n)
        (PhyslibColdAtoms.CondensateBell.bob n 0) ∈
      PhyslibQuantumMechanics.Fine.localPolytope ∧
    (∀ (A B : Bool → ℝ) (x y : Bool),
        |PhyslibQuantumMechanics.Fine.score (PhyslibColdAtoms.PopulationBell.fixed n A B) x y| <
          2 * √2) ∧
      PhyslibQuantumMechanics.Fine.score
          ((PhyslibColdAtoms.PopulationBell.pair n).tuned (fun x => 1) 0) false false =
        2 * √2
```

Hypotheses:

- `hn : 0 < n`

### `PhyslibColdAtoms.PopulationBell.two_and_ten`

```lean
theorem PhyslibColdAtoms.PopulationBell.two_and_ten :
  PhyslibColdAtoms.PopulationBell.fixed 2 (PhyslibColdAtoms.CondensateBell.alice 2)
        (PhyslibColdAtoms.CondensateBell.bob 2 0) ∈
      PhyslibQuantumMechanics.Fine.localPolytope ∧
    (∀ (A B : Bool → ℝ) (x y : Bool),
        |PhyslibQuantumMechanics.Fine.score (PhyslibColdAtoms.PopulationBell.fixed 2 A B) x y| <
          2 * √2) ∧
      PhyslibQuantumMechanics.Fine.score
          ((PhyslibColdAtoms.PopulationBell.pair 2).tuned (fun x => 1) 0) false false =
        2 * √2
```
