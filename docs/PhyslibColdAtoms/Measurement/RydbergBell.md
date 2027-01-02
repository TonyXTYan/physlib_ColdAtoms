# Equatorial analysis of a Rydberg pair

Module `PhyslibColdAtoms.Measurement.RydbergBell`, source [`PhyslibColdAtoms/Measurement/RydbergBell.lean`](../../../PhyslibColdAtoms/Measurement/RydbergBell.lean).

## Overview

Each station applies a resonant π/2 pulse to its logical levels.
An independent shared fair coin interchanges the two local port labels
at both stations before loss is applied. It removes the single-particle
bias from residual double excitation and leaves every product unchanged.

## Key results

* `prob_eq` derives all four joint probabilities from the coherent state.
* `equatorial_max` finds the largest absolute score attainable by changing
  only the phases. `gap` compares this with arbitrary unit Bloch axes.
* `restricted` exhibits an entangled state whose equatorial experiment
  admits a local model even though other axes yield a violation.
* `ideal_eq` recovers the full ideal circuit table at a finite detuning.

## Hypotheses

The shared coin is chosen independently of the state and settings.
The resonant analysers are ideal. The logical outputs here are the
inputs to local readout with possible loss.

### `PhyslibColdAtoms.Rydberg.raw`

Direct Born rule on the prepared atom pair.

```lean
def PhyslibColdAtoms.Rydberg.raw (B α β : ℝ) : Fin 2 → Fin 2 → ℝ
```

Definition:

```lean
def raw (B α β : ℝ) : Fin 2 → Fin 2 → ℝ :=
  Bell.outProb (splitter α) (splitter β) (pair B).amp
```

### `PhyslibColdAtoms.Rydberg.raw_total`

```lean
theorem PhyslibColdAtoms.Rydberg.raw_total (B α β : ℝ) :
  ∑ i, ∑ j, PhyslibColdAtoms.Rydberg.raw B α β i j = 1
```

### `PhyslibColdAtoms.Rydberg.raw_corr`

The 10 amplitude affects the normalisation. The absent 01
component prevents a second, phase-difference fringe.

```lean
theorem PhyslibColdAtoms.Rydberg.raw_corr (B α β : ℝ) :
  PhyslibQuantumMechanics.Bell.corr (PhyslibColdAtoms.Rydberg.raw B α β) =
    PhyslibColdAtoms.Rydberg.visibility B * -Real.cos (α + β)
```

### `PhyslibColdAtoms.Rydberg.prob`

Both ports are reversed with probability one half.

```lean
def PhyslibColdAtoms.Rydberg.prob (B α β : ℝ) (i j : Fin 2) : ℝ
```

Definition:

```lean
def prob (B α β : ℝ) (i j : Fin 2) : ℝ :=
  (raw B α β i j + raw B α β (1 - i) (1 - j)) / 2
```

### `PhyslibColdAtoms.Rydberg.prob_eq`

```lean
theorem PhyslibColdAtoms.Rydberg.prob_eq (B α β : ℝ) :
  PhyslibColdAtoms.Rydberg.prob B α β =
    PhyslibQuantumMechanics.AtomicBell.fair
      (PhyslibColdAtoms.Rydberg.visibility B * -Real.cos (α + β))
```

### `PhyslibColdAtoms.Rydberg.fringe`

Equatorial product expectation of the logical outputs.

```lean
def PhyslibColdAtoms.Rydberg.fringe (B α β : ℝ) : ℝ
```

Definition:

```lean
def fringe (B α β : ℝ) : ℝ := Bell.corr (prob B α β)
```

### `PhyslibColdAtoms.Rydberg.fringe_eq`

```lean
theorem PhyslibColdAtoms.Rydberg.fringe_eq (B α β : ℝ) :
  PhyslibColdAtoms.Rydberg.fringe B α β = PhyslibColdAtoms.Rydberg.visibility B * -Real.cos (α + β)
```

### `PhyslibColdAtoms.Rydberg.equatorial_max`

The phase settings 0, π/2 and 3π/4, 5π/4 attain the optimum
within this measurement family.

```lean
theorem PhyslibColdAtoms.Rydberg.equatorial_max (B : ℝ) :
  IsGreatest
    {s |
      ∃ a b c d,
        s = |PhyslibQuantumMechanics.Bell.bellS (PhyslibColdAtoms.Rydberg.fringe B) a b c d|}
    (2 * √2 * PhyslibColdAtoms.Rydberg.visibility B)
```

### `PhyslibColdAtoms.Rydberg.gap`

The unrestricted and phase-only maxima differ in square by four
times the conditional excitation error.

```lean
theorem PhyslibColdAtoms.Rydberg.gap (B : ℝ) :
  (2 * √(2 - PhyslibColdAtoms.Rydberg.leak B)) ^ 2 -
      (2 * √2 * PhyslibColdAtoms.Rydberg.visibility B) ^ 2 =
    4 * PhyslibColdAtoms.Rydberg.leak B
```

### `PhyslibColdAtoms.Rydberg.target`

Positive CHSH orientation, using the same phases as the momentum pair.

```lean
def PhyslibColdAtoms.Rydberg.target (B : ℝ) (x y : Bool) : ℝ
```

Definition:

```lean
def target (B : ℝ) (x y : Bool) : ℝ :=
  visibility B * (if x && y then -(√2 / 2) else √2 / 2)
```

### `PhyslibColdAtoms.Rydberg.target_eq`

```lean
theorem PhyslibColdAtoms.Rydberg.target_eq (B : ℝ) (x y : Bool) :
  PhyslibColdAtoms.Rydberg.prob B (if x = true then Real.pi / 2 else 0)
      (if y = true then 5 * Real.pi / 4 else 3 * Real.pi / 4) =
    PhyslibQuantumMechanics.AtomicBell.fair (PhyslibColdAtoms.Rydberg.target B x y)
```

### `PhyslibColdAtoms.Rydberg.ports`

Output law before detector loss, for arbitrary interaction B.

```lean
def PhyslibColdAtoms.Rydberg.ports (B : ℝ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def ports (B : ℝ) : Fine.Table := fun x y a b =>
  prob B (if x then π / 2 else 0) (if y then 5 * π / 4 else 3 * π / 4)
    (if a then 1 else 0) (if b then 1 else 0)
```

### `PhyslibColdAtoms.Rydberg.ports_eq`

```lean
theorem PhyslibColdAtoms.Rydberg.ports_eq (B : ℝ) :
  PhyslibColdAtoms.Rydberg.ports B =
    PhyslibQuantumMechanics.Fine.isotropic (PhyslibColdAtoms.Rydberg.visibility B * (√2 / 2))
```

### `PhyslibColdAtoms.Rydberg.phase_local_iff`

On the recorded phases, with no detector loss, the complete table
admits a local model exactly when the conditional error reaches a half.

```lean
theorem PhyslibColdAtoms.Rydberg.phase_local_iff (B : ℝ) :
  PhyslibColdAtoms.Rydberg.ports B ∈ PhyslibQuantumMechanics.Fine.localPolytope ↔
    1 / 2 ≤ PhyslibColdAtoms.Rydberg.leak B
```

### `PhyslibColdAtoms.Rydberg.restricted`

At B = 3/4 a phase scan cannot violate CHSH, even without loss.
A different choice of projective axes on the coherent state can.

```lean
theorem PhyslibColdAtoms.Rydberg.restricted :
  PhyslibColdAtoms.Rydberg.ports (3 / 4) ∈ PhyslibQuantumMechanics.Fine.localPolytope ∧
    (∀ (a b c d : ℝ),
        |PhyslibQuantumMechanics.Bell.bellS (PhyslibColdAtoms.Rydberg.fringe (3 / 4)) a b c d| ≤
          2) ∧
      ∃
        s ∈
          PhyslibQuantumMechanics.TwoQubit.scores
            (PhyslibQuantumMechanics.TwoQubit.tensor (PhyslibColdAtoms.Rydberg.pair (3 / 4)).state),
        2 < s
```

### `PhyslibColdAtoms.Rydberg.ideal`

Exact revival of the shifted arm with no detector loss.

```lean
def PhyslibColdAtoms.Rydberg.ideal : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def ideal : Fine.Table := ports (√3)
```

### `PhyslibColdAtoms.Rydberg.ideal_eq`

```lean
theorem PhyslibColdAtoms.Rydberg.ideal_eq :
  PhyslibColdAtoms.Rydberg.ideal = PhyslibQuantumMechanics.Circuit.ideal
```
