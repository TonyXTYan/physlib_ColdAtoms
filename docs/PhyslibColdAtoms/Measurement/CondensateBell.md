# CHSH with collective rotations and count parity

Module `PhyslibColdAtoms.Measurement.CondensateBell`, source [`PhyslibColdAtoms/Measurement/CondensateBell.lean`](../../../PhyslibColdAtoms/Measurement/CondensateBell.lean).

## Overview

Two spatially separated spinor condensates contain N and M atoms, both
positive. Rotate every atom at each site through the same equatorial
basis change. Count the atoms in the negative port and return the parity.
This binary measurement is available without individual addressing.
Every count is assigned, for odd and even populations alike.

## Key results

* `table_eq` derives all sixteen probabilities by summing the joint
  count law. `corr` gives V cos(Nα + Mβ + φ).
* `tuned` compensates the phase of the source. `ideal` recovers the
  full ideal two-qubit circuit distribution at unit contrast.
* `equatorial_max` gives the attained absolute maximum 2√2 |V|.
  `all_local_iff` gives the visibility threshold for locality of every
  two-setting table within this measurement family.

## Hypotheses

The cat source, homogeneous local pulses and number-resolving detection
are ideal apart from the stated mixture of relative signs. The choice
of optimal angles uses each station's own population and the calibrated
source phase. The bound concerns equatorial rotations followed by parity.

### `PhyslibColdAtoms.CondensateBell.table`

Send each count pair to exactly one output pair.

```lean
def PhyslibColdAtoms.CondensateBell.table (N M : ℕ) (V φ : ℝ) (α β : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def table (N M : ℕ) (V φ : ℝ) (α β : Bool → ℝ) : Fine.Table := fun x y a b =>
  ∑ k ∈ range (N + 1), ∑ l ∈ range (M + 1),
    if parity k = a ∧ parity l = b then counts N M V φ (α x) (β y) k l else 0
```

### `PhyslibColdAtoms.CondensateBell.all_counts`

No trial is excluded by taking parity.

```lean
theorem PhyslibColdAtoms.CondensateBell.all_counts (N M : ℕ) (V φ : ℝ) (α β : Bool → ℝ) (x y : Bool) :
  ∑ a, ∑ b, PhyslibColdAtoms.CondensateBell.table N M V φ α β x y a b =
    ∑ k ∈ Finset.range (N + 1),
      ∑ l ∈ Finset.range (M + 1), PhyslibColdAtoms.CondensateBell.counts N M V φ (α x) (β y) k l
```

### `PhyslibColdAtoms.CondensateBell.table_eq`

Pairing counts of the same parity preserves the entire interference term.

```lean
theorem PhyslibColdAtoms.CondensateBell.table_eq {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (V φ : ℝ)
  (α β : Bool → ℝ) :
  PhyslibColdAtoms.CondensateBell.table N M V φ α β =
    PhyslibColdAtoms.CondensateBell.phaseTable V φ (fun x => ↑N * α x) fun y => ↑M * β y
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.valid`

```lean
theorem PhyslibColdAtoms.CondensateBell.valid {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {V : ℝ} (hV : |V| ≤ 1)
  (φ : ℝ) (α β : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibColdAtoms.CondensateBell.table N M V φ α β)
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`
- `hV : |V| ≤ 1`

### `PhyslibColdAtoms.CondensateBell.noSignalling`

```lean
theorem PhyslibColdAtoms.CondensateBell.noSignalling {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (V φ : ℝ)
  (α β : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibColdAtoms.CondensateBell.table N M V φ α β)
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.corr`

```lean
theorem PhyslibColdAtoms.CondensateBell.corr {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) (α β : Bool → ℝ)
  (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibColdAtoms.CondensateBell.table N M V φ α β) x y =
    V * Real.cos (↑N * α x + ↑M * β y + φ)
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.incoherent_table`

Without coherence, the outputs are independent fair bits at every angle.

```lean
theorem PhyslibColdAtoms.CondensateBell.incoherent_table {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (φ : ℝ)
  (α β : Bool → ℝ) :
  PhyslibColdAtoms.CondensateBell.table N M 0 φ α β = PhyslibQuantumMechanics.Fine.isotropic 0
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.tuned`

Scale each azimuth inversely with its local population.

```lean
theorem PhyslibColdAtoms.CondensateBell.tuned {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) :
  PhyslibColdAtoms.CondensateBell.table N M V φ (PhyslibColdAtoms.CondensateBell.alice N)
      (PhyslibColdAtoms.CondensateBell.bob M φ) =
    PhyslibQuantumMechanics.Fine.isotropic (V * (√2 / 2))
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.ideal`

```lean
theorem PhyslibColdAtoms.CondensateBell.ideal {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (φ : ℝ) :
  PhyslibColdAtoms.CondensateBell.table N M 1 φ (PhyslibColdAtoms.CondensateBell.alice N)
      (PhyslibColdAtoms.CondensateBell.bob M φ) =
    PhyslibQuantumMechanics.Circuit.ideal
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.score_le`

```lean
theorem PhyslibColdAtoms.CondensateBell.score_le {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (V φ : ℝ)
  (α β : Bool → ℝ) (x y : Bool) :
  |PhyslibQuantumMechanics.Fine.score (PhyslibColdAtoms.CondensateBell.table N M V φ α β) x y| ≤
    2 * √2 * |V|
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.equatorial_max`

```lean
theorem PhyslibColdAtoms.CondensateBell.equatorial_max {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) :
  IsGreatest
    {s |
      ∃ α β,
        s =
          |PhyslibQuantumMechanics.Fine.score (PhyslibColdAtoms.CondensateBell.table N M V φ α β)
              false false|}
    (2 * √2 * |V|)
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.tuned_local_iff`

```lean
theorem PhyslibColdAtoms.CondensateBell.tuned_local_iff {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) :
  PhyslibColdAtoms.CondensateBell.table N M V φ (PhyslibColdAtoms.CondensateBell.alice N)
        (PhyslibColdAtoms.CondensateBell.bob M φ) ∈
      PhyslibQuantumMechanics.Fine.localPolytope ↔
    √2 * |V| ≤ 1
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.all_local_iff`

For each choice of two local settings there is a local model precisely
up to the critical contrast. The models may depend on the choice of settings.

```lean
theorem PhyslibColdAtoms.CondensateBell.all_local_iff {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {V : ℝ}
  (hV : |V| ≤ 1) (φ : ℝ) :
  (∀ (α β : Bool → ℝ),
      PhyslibColdAtoms.CondensateBell.table N M V φ α β ∈
        PhyslibQuantumMechanics.Fine.localPolytope) ↔
    √2 * |V| ≤ 1
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`
- `hV : |V| ≤ 1`
