# The two-site parity fringe

Module `PhyslibColdAtoms.Measurement.CondensatePhase`, source [`PhyslibColdAtoms/Measurement/CondensatePhase.lean`](../../../PhyslibColdAtoms/Measurement/CondensatePhase.lean).

## Overview

For two spinor condensates, write A and B for the phases accumulated
by the entire clouds. The local outputs are the parities of the numbers
in one spin port, with even assigned to false. The relative phase of
the source contributes an offset φ. A signed contrast V allows either
relative sign of the coherent branches.

## Key results

* `phaseTable_marginals` gives a fair bit at each station.
* `phaseTable_score_le` bounds all eight CHSH expressions.
* `phaseTable_tuned` evaluates the four pairs of quadrature settings
  after compensating the offset.

The controls `alice` and `bob` convert the target phases to single-atom
angles when each nonzero local population is known before the pulse.

### `PhyslibColdAtoms.CondensateBell.phaseTable`

Parity probabilities in terms of the accumulated phases.

```lean
def PhyslibColdAtoms.CondensateBell.phaseTable (V φ : ℝ) (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def phaseTable (V φ : ℝ) (A B : Bool → ℝ) : Fine.Table := fun x y a b =>
  (1 + Circuit.sign a * Circuit.sign b * (V * cos (A x + B y + φ))) / 4
```

### `PhyslibColdAtoms.CondensateBell.phaseTable_marginals`

```lean
theorem PhyslibColdAtoms.CondensateBell.phaseTable_marginals (V φ : ℝ) (A B : Bool → ℝ) (x y c : Bool) :
  ∑ b, PhyslibColdAtoms.CondensateBell.phaseTable V φ A B x y c b = 1 / 2 ∧
    ∑ a, PhyslibColdAtoms.CondensateBell.phaseTable V φ A B x y a c = 1 / 2
```

### `PhyslibColdAtoms.CondensateBell.phaseTable_noSignalling`

```lean
theorem PhyslibColdAtoms.CondensateBell.phaseTable_noSignalling (V φ : ℝ) (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibColdAtoms.CondensateBell.phaseTable V φ A B)
```

### `PhyslibColdAtoms.CondensateBell.phaseTable_valid`

```lean
theorem PhyslibColdAtoms.CondensateBell.phaseTable_valid {V : ℝ} (hV : |V| ≤ 1) (φ : ℝ) (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibColdAtoms.CondensateBell.phaseTable V φ A B)
```

Hypotheses:

- `hV : |V| ≤ 1`

### `PhyslibColdAtoms.CondensateBell.phaseTable_corr`

```lean
theorem PhyslibColdAtoms.CondensateBell.phaseTable_corr (V φ : ℝ) (A B : Bool → ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibColdAtoms.CondensateBell.phaseTable V φ A B) x y =
    V * Real.cos (A x + B y + φ)
```

### `PhyslibColdAtoms.CondensateBell.phaseTable_score_le`

Each choice of the negative term and either overall sign.

```lean
theorem PhyslibColdAtoms.CondensateBell.phaseTable_score_le (V φ : ℝ) (A B : Bool → ℝ) (x y : Bool) :
  |PhyslibQuantumMechanics.Fine.score (PhyslibColdAtoms.CondensateBell.phaseTable V φ A B) x y| ≤
    2 * √2 * |V|
```

### `PhyslibColdAtoms.CondensateBell.phaseTable_tuned`

Reversing Bob's angle converts the cosine of the sum to a cosine
of the difference. A common shift on Bob's arm cancels the source phase.

```lean
theorem PhyslibColdAtoms.CondensateBell.phaseTable_tuned (V φ : ℝ) :
  (PhyslibColdAtoms.CondensateBell.phaseTable V φ PhyslibQuantumMechanics.Circuit.alice fun y =>
      -PhyslibQuantumMechanics.Circuit.bob y - φ) =
    PhyslibQuantumMechanics.Fine.isotropic (V * (√2 / 2))
```

### `PhyslibColdAtoms.CondensateBell.alice`

Single-atom equatorial azimuth at Alice's site.

```lean
def PhyslibColdAtoms.CondensateBell.alice (N : ℕ) (x : Bool) : ℝ
```

Definition:

```lean
def alice (N : ℕ) (x : Bool) : ℝ := Circuit.alice x / N
```

### `PhyslibColdAtoms.CondensateBell.bob`

Bob compensates the source phase before dividing by his population.

```lean
def PhyslibColdAtoms.CondensateBell.bob (M : ℕ) (φ : ℝ) (y : Bool) : ℝ
```

Definition:

```lean
def bob (M : ℕ) (φ : ℝ) (y : Bool) : ℝ := (-Circuit.bob y - φ) / M
```

### `PhyslibColdAtoms.CondensateBell.alice_phase`

```lean
theorem PhyslibColdAtoms.CondensateBell.alice_phase {N : ℕ} (hN : 0 < N) (x : Bool) :
  ↑N * PhyslibColdAtoms.CondensateBell.alice N x = PhyslibQuantumMechanics.Circuit.alice x
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibColdAtoms.CondensateBell.bob_phase`

```lean
theorem PhyslibColdAtoms.CondensateBell.bob_phase {M : ℕ} (hM : 0 < M) (φ : ℝ) (y : Bool) :
  ↑M * PhyslibColdAtoms.CondensateBell.bob M φ y = -PhyslibQuantumMechanics.Circuit.bob y - φ
```

Hypotheses:

- `hM : 0 < M`
