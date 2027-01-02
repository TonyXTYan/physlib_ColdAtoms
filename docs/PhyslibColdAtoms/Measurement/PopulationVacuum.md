# Parity records when a region is empty

Module `PhyslibColdAtoms.Measurement.PopulationVacuum`, source [`PhyslibColdAtoms/Measurement/PopulationVacuum.lean`](../../../PhyslibColdAtoms/Measurement/PopulationVacuum.lean).

In the empty sectors the preparation here is a product of fully
polarised clouds. Count every atom after the balanced spin rotation.
A nonempty cloud has fair parity. The vacuum contains zero atoms in
the negative port, so its parity is even (+1).

* `single_count` includes the zero-atom case of the binomial law.
* `vacant_score` gives two for two empty regions and zero for one.
* `vacant_local` gives a local model for the full table.

No claim about an arbitrary one-sided state is needed. The preparation
of the occupied side is part of this model.

### `PhyslibColdAtoms.PopulationBell.single`

Parity probabilities for one fully polarised cloud.

```lean
def PhyslibColdAtoms.PopulationBell.single (N : ℕ) (a : Bool) : ℝ
```

Definition:

```lean
def single (N : ℕ) (a : Bool) : ℝ := if N = 0 then (if a then 0 else 1) else 1 / 2
```

### `PhyslibColdAtoms.PopulationBell.single_count`

```lean
theorem PhyslibColdAtoms.PopulationBell.single_count (N : ℕ) (a : Bool) :
  (∑ k ∈ Finset.range (N + 1),
      if PhyslibColdAtoms.CondensateBell.parity k = a then
        PhyslibColdAtoms.CondensateBell.weight N k
      else 0) =
    PhyslibColdAtoms.PopulationBell.single N a
```

### `PhyslibColdAtoms.PopulationBell.vacant`

Two independent polarised inputs, used whenever a site is empty.

```lean
def PhyslibColdAtoms.PopulationBell.vacant (N M : ℕ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def vacant (N M : ℕ) : Table := fun _ _ a b => single N a * single M b
```

### `PhyslibColdAtoms.PopulationBell.vacant_counts`

The underlying joint counts are independent binomial variables.

```lean
theorem PhyslibColdAtoms.PopulationBell.vacant_counts (N M : ℕ) (x y a b : Bool) :
  PhyslibColdAtoms.PopulationBell.vacant N M x y a b =
    ∑ k ∈ Finset.range (N + 1),
      ∑ l ∈ Finset.range (M + 1),
        if
            PhyslibColdAtoms.CondensateBell.parity k = a ∧
              PhyslibColdAtoms.CondensateBell.parity l = b then
          PhyslibColdAtoms.CondensateBell.weight N k * PhyslibColdAtoms.CondensateBell.weight M l
        else 0
```

### `PhyslibColdAtoms.PopulationBell.vacant_valid`

```lean
theorem PhyslibColdAtoms.PopulationBell.vacant_valid (N M : ℕ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibColdAtoms.PopulationBell.vacant N M)
```

### `PhyslibColdAtoms.PopulationBell.vacant_noSignalling`

```lean
theorem PhyslibColdAtoms.PopulationBell.vacant_noSignalling (N M : ℕ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibColdAtoms.PopulationBell.vacant N M)
```

### `PhyslibColdAtoms.PopulationBell.vacant_corr`

```lean
theorem PhyslibColdAtoms.PopulationBell.vacant_corr (N M : ℕ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibColdAtoms.PopulationBell.vacant N M) x y =
    if N = 0 ∧ M = 0 then 1 else 0
```

### `PhyslibColdAtoms.PopulationBell.vacant_score`

```lean
theorem PhyslibColdAtoms.PopulationBell.vacant_score (N M : ℕ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score (PhyslibColdAtoms.PopulationBell.vacant N M) x y =
    if N = 0 ∧ M = 0 then 2 else 0
```

### `PhyslibColdAtoms.PopulationBell.vacant_local`

```lean
theorem PhyslibColdAtoms.PopulationBell.vacant_local (N M : ℕ) :
  PhyslibColdAtoms.PopulationBell.vacant N M ∈ PhyslibQuantumMechanics.Fine.localPolytope
```
