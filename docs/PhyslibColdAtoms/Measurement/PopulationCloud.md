# Population-dependent rotations with all trials retained

Module `PhyslibColdAtoms.Measurement.PopulationCloud`, source [`PhyslibColdAtoms/Measurement/PopulationCloud.lean`](../../../PhyslibColdAtoms/Measurement/PopulationCloud.lean).

## Overview

On trials with two nonempty regions the source supplies the specified
two-branch condensate with signed contrast V and phase φ. If either
region is empty the other is fully polarised. A local pulse is followed
by parity counting, including even parity for the vacuum. Each station
can set its own pulse from its own atom number before the setting bit
selects one of two angles.

## Key results

* `cloud_counts` recovers all cells from the count law.
* `Source.tuned_score` adds the deterministic contribution of the double
  vacuum to the weighted contrast. One-sided trials give zero product.
* `Source.tuned_local_iff` tests the full recorded law for locality.
* `Source.maximum` shows that for nonnegative contrasts, local counts
  suffice to attain the upper bound even with both counts announced.
  `Source.all_local_iff` gives the corresponding locality threshold.

The local number information is assumed available without disturbing
the supplied state. The phase is common and calibrated. Population
fluctuations and the contrast may be correlated.

### `PhyslibColdAtoms.PopulationBell.cloud`

Parity law in a given sector. An empty region is retained.

```lean
def PhyslibColdAtoms.PopulationBell.cloud (N M : ℕ) (V φ : ℝ) (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def cloud (N M : ℕ) (V φ : ℝ) (A B : Bool → ℝ) : Table :=
  if N = 0 ∨ M = 0 then vacant N M else CondensateBell.table N M V φ A B
```

### `PhyslibColdAtoms.PopulationBell.cloud_counts`

The count formula with zero contrast in empty sectors reduces to
the independent binomial weights of the polarised preparation.

```lean
theorem PhyslibColdAtoms.PopulationBell.cloud_counts (N M : ℕ) (V φ : ℝ) (A B : Bool → ℝ) (x y a b : Bool) :
  PhyslibColdAtoms.PopulationBell.cloud N M V φ A B x y a b =
    ∑ k ∈ Finset.range (N + 1),
      ∑ l ∈ Finset.range (M + 1),
        if
            PhyslibColdAtoms.CondensateBell.parity k = a ∧
              PhyslibColdAtoms.CondensateBell.parity l = b then
          PhyslibColdAtoms.CondensateBell.counts N M (if N = 0 ∨ M = 0 then 0 else V) φ (A x) (B y)
            k l
        else 0
```

### `PhyslibColdAtoms.PopulationBell.cloud_valid`

```lean
theorem PhyslibColdAtoms.PopulationBell.cloud_valid (N M : ℕ) {V : ℝ} (hv : |V| ≤ 1) (φ : ℝ)
  (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibColdAtoms.PopulationBell.cloud N M V φ A B)
```

Hypotheses:

- `hv : |V| ≤ 1`

### `PhyslibColdAtoms.PopulationBell.cloud_noSignalling`

```lean
theorem PhyslibColdAtoms.PopulationBell.cloud_noSignalling (N M : ℕ) (V φ : ℝ) (A B : Bool → ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibColdAtoms.PopulationBell.cloud N M V φ A B)
```

### `PhyslibColdAtoms.PopulationBell.contribution`

Signed contribution of a sector under the local tuning.

```lean
def PhyslibColdAtoms.PopulationBell.contribution (N M : ℕ) (V : ℝ) : ℝ
```

Definition:

```lean
def contribution (N M : ℕ) (V : ℝ) : ℝ :=
  (if N = 0 ∧ M = 0 then 2 else 0) + 2 * √2 * (if N = 0 ∨ M = 0 then 0 else V)
```

### `PhyslibColdAtoms.PopulationBell.cloud_score_le`

```lean
theorem PhyslibColdAtoms.PopulationBell.cloud_score_le (N M : ℕ) (V φ : ℝ) (A B : Bool → ℝ) (x y : Bool) :
  |PhyslibQuantumMechanics.Fine.score (PhyslibColdAtoms.PopulationBell.cloud N M V φ A B) x y| ≤
    PhyslibColdAtoms.PopulationBell.contribution N M |V|
```

### `PhyslibColdAtoms.PopulationBell.cloud_tuned_score`

```lean
theorem PhyslibColdAtoms.PopulationBell.cloud_tuned_score (N M : ℕ) (V φ : ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibColdAtoms.PopulationBell.cloud N M V φ (PhyslibColdAtoms.CondensateBell.alice N)
        (PhyslibColdAtoms.CondensateBell.bob M φ))
      x y =
    PhyslibColdAtoms.PopulationBell.contribution N M (if (x || y) = true then 0 else V)
```

### `PhyslibColdAtoms.PopulationBell.Source.clouds`

All sectors with a common source phase and label-dependent contrast.

```lean
def PhyslibColdAtoms.PopulationBell.Source.clouds.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) (V : ι → ℝ) (φ : ℝ) (i : ι) :
  (Bool → ℝ) → (Bool → ℝ) → PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def clouds (V : ι → ℝ) (φ : ℝ) (i : ι) : (Bool → ℝ) → (Bool → ℝ) → Table :=
  cloud (S.left i) (S.right i) (V i) φ
```

### `PhyslibColdAtoms.PopulationBell.Source.tuned`

Compensate the common offset at Bob and scale by the two local sizes.

```lean
def PhyslibColdAtoms.PopulationBell.Source.tuned.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) (V : ι → ℝ) (φ : ℝ) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def tuned (V : ι → ℝ) (φ : ℝ) : Table :=
  S.adapted (S.clouds V φ) alice (fun M => bob M φ)
```

### `PhyslibColdAtoms.PopulationBell.Source.vacuum`

Total weight of the double vacuum.

```lean
def PhyslibColdAtoms.PopulationBell.Source.vacuum.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) : ℝ
```

Definition:

```lean
def vacuum : ℝ :=
  ∑ i, if S.left i = 0 ∧ S.right i = 0 then S.weight i else 0
```

### `PhyslibColdAtoms.PopulationBell.Source.contrast`

The unnormalised contrast carried by trials with both sites occupied.

```lean
def PhyslibColdAtoms.PopulationBell.Source.contrast.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) (V : ι → ℝ) : ℝ
```

Definition:

```lean
def contrast (V : ι → ℝ) : ℝ :=
  ∑ i, S.weight i * (if S.left i = 0 ∨ S.right i = 0 then 0 else V i)
```

### `PhyslibColdAtoms.PopulationBell.Source.vacuum_mem`

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.vacuum_mem.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) : S.vacuum ∈ Set.Icc 0 1
```

### `PhyslibColdAtoms.PopulationBell.Source.sum_contribution`

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.sum_contribution.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) (V : ι → ℝ) :
  ∑ i, S.weight i * PhyslibColdAtoms.PopulationBell.contribution (S.left i) (S.right i) (V i) =
    2 * S.vacuum + 2 * √2 * S.contrast V
```

### `PhyslibColdAtoms.PopulationBell.Source.tuned_valid`

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.tuned_valid.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) {V : ι → ℝ}
  (hV : ∀ (i : ι), 0 < S.weight i → |V i| ≤ 1) (φ : ℝ) :
  PhyslibQuantumMechanics.Fine.Valid (S.tuned V φ)
```

Hypotheses:

- `hV : ∀ (i : ι), 0 < S.weight i → |V i| ≤ 1`

### `PhyslibColdAtoms.PopulationBell.Source.tuned_noSignalling`

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.tuned_noSignalling.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) (V : ι → ℝ) (φ : ℝ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (S.tuned V φ)
```

### `PhyslibColdAtoms.PopulationBell.Source.tuned_score`

Every signed facet includes the double vacuum. The other occupied
trials contribute only to the intended facet.

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.tuned_score.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) (V : ι → ℝ) (φ : ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score (S.tuned V φ) x y =
    2 * S.vacuum + if (x || y) = true then 0 else 2 * √2 * S.contrast V
```

### `PhyslibColdAtoms.PopulationBell.Source.tuned_local_iff`

Exact locality criterion for the calibrated settings, allowing
signed contrast and arbitrary proportions of empty trials.

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.tuned_local_iff.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) {V : ι → ℝ}
  (hV : ∀ (i : ι), 0 < S.weight i → |V i| ≤ 1) (φ : ℝ) :
  S.tuned V φ ∈ PhyslibQuantumMechanics.Fine.localPolytope ↔ |S.vacuum + √2 * S.contrast V| ≤ 1
```

Hypotheses:

- `hV : ∀ (i : ι), 0 < S.weight i → |V i| ≤ 1`

### `PhyslibColdAtoms.PopulationBell.Source.maximum`

With nonnegative contrast the same local programmes maximise the
score on every occupied sector. Public count information cannot improve it.

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.maximum.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) {V : ι → ℝ}
  (hV : ∀ (i : ι), 0 < S.weight i → V i ∈ Set.Icc 0 1) (φ : ℝ) :
  IsGreatest (S.adaptedScores (S.clouds V φ) false false) (2 * S.vacuum + 2 * √2 * S.contrast V) ∧
    IsGreatest (S.announcedScores (S.clouds V φ) false false) (2 * S.vacuum + 2 * √2 * S.contrast V)
```

Hypotheses:

- `hV : ∀ (i : ι), 0 < S.weight i → V i ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.PopulationBell.Source.all_local_iff`

The exact threshold for locality for every two-setting choice even
with both counts available. Each choice may have its own local model.

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.all_local_iff.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) {V : ι → ℝ}
  (hV : ∀ (i : ι), 0 < S.weight i → V i ∈ Set.Icc 0 1) (φ : ℝ) :
  (∀ (A B : ℕ × ℕ → Bool → ℝ),
      S.announced (S.clouds V φ) A B ∈ PhyslibQuantumMechanics.Fine.localPolytope) ↔
    S.vacuum + √2 * S.contrast V ≤ 1
```

Hypotheses:

- `hV : ∀ (i : ι), 0 < S.weight i → V i ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.PopulationBell.Source.tuned_ideal`

If both sites are always occupied at unit contrast, scaling the
angles by the local populations recovers every ideal circuit cell.

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.tuned_ideal.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι)
  (h : ∀ (i : ι), 0 < S.weight i → 0 < S.left i ∧ 0 < S.right i) (φ : ℝ) :
  S.tuned (fun x => 1) φ = PhyslibQuantumMechanics.Circuit.ideal
```

Hypotheses:

- `h : ∀ (i : ι), 0 < S.weight i → 0 < S.left i ∧ 0 < S.right i`
