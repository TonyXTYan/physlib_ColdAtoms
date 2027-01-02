# Bell statistics with fluctuating atom numbers

Module `PhyslibColdAtoms.Measurement.PopulationLaw`, source [`PhyslibColdAtoms/Measurement/PopulationLaw.lean`](../../../PhyslibColdAtoms/Measurement/PopulationLaw.lean).

## Overview

A finite source label specifies the atom counts in Alice's and Bob's
regions. Different labels may give the same counts. Their probabilities
are common to all four setting pairs, with no assumption that the two
populations are independent. An empty region still supplies a binary
output according to the specified sector table.

## Key results

* `Source.mix_apply` and `Source.score_mix` give the unconditional law
  and all four signed scores.
* `Source.valid`, `Source.noSignalling` and `Source.local_of_local` lift
  sector properties to the whole ensemble.
* `Source.score_eq_iff` characterises equality in the absolute bound.
  All occupied sectors must saturate it in the same orientation.
* `Source.herald` conditions the law on a count test before choosing the
  settings. `Source.herald_mix` gives the unnormalised cell weights.

## Hypotheses

The count distribution describes a classical mixture. Each occupied
sector must supply the hypotheses of the result being applied. The
herald must have positive probability and be independent of the choice
of settings conditional on the source label.

### `PhyslibColdAtoms.PopulationBell.Source`

Classical source labels and the local populations recorded before the
settings. Labels of zero probability are allowed.

```lean
structure PhyslibColdAtoms.PopulationBell.Source.{u_1} (ι : Type u_1) [Fintype ι] : Type u_1
```

Definition:

```lean
structure Source (ι : Type*) [Fintype ι] where
  /-- Number of atoms in Alice's region. -/
  left : ι → ℕ
  /-- Number of atoms in Bob's region. -/
  right : ι → ℕ
  /-- Probability of the label, independent of both settings. -/
  weight : ι → ℝ
  /-- Each weight is nonnegative. -/
  nonneg : ∀ i, 0 ≤ weight i
  /-- No further normalisation or loss of trials. -/
  total : ∑ i, weight i = 1
```

### `PhyslibColdAtoms.PopulationBell.Source.mix`

Forget the label after assigning two outputs on every trial.

```lean
def PhyslibColdAtoms.PopulationBell.Source.mix.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) (T : ι → PhyslibQuantumMechanics.Fine.Table) :
  PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def mix (T : ι → Table) : Table := fun x y a b => ∑ i, S.weight i * T i x y a b
```

### `PhyslibColdAtoms.PopulationBell.Source.mix_apply`

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.mix_apply.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) (T : ι → PhyslibQuantumMechanics.Fine.Table)
  (x y a b : Bool) : S.mix T x y a b = ∑ i, S.weight i * T i x y a b
```

### `PhyslibColdAtoms.PopulationBell.Source.corr_mix`

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.corr_mix.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) (T : ι → PhyslibQuantumMechanics.Fine.Table)
  (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (S.mix T) x y =
    ∑ i, S.weight i * PhyslibQuantumMechanics.Fine.corr (T i) x y
```

### `PhyslibColdAtoms.PopulationBell.Source.score_mix`

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.score_mix.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) (T : ι → PhyslibQuantumMechanics.Fine.Table)
  (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score (S.mix T) x y =
    ∑ i, S.weight i * PhyslibQuantumMechanics.Fine.score (T i) x y
```

### `PhyslibColdAtoms.PopulationBell.Source.mix_eq`

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.mix_eq.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) {T : ι → PhyslibQuantumMechanics.Fine.Table}
  {P : PhyslibQuantumMechanics.Fine.Table} (h : ∀ (i : ι), 0 < S.weight i → T i = P) : S.mix T = P
```

Hypotheses:

- `h : ∀ (i : ι), 0 < S.weight i → T i = P`

### `PhyslibColdAtoms.PopulationBell.Source.mix_isotropic`

Arbitrary signed contrasts combine linearly in the isotropic family.

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.mix_isotropic.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) (v : ι → ℝ) :
  (S.mix fun i => PhyslibQuantumMechanics.Fine.isotropic (v i)) =
    PhyslibQuantumMechanics.Fine.isotropic (∑ i, S.weight i * v i)
```

### `PhyslibColdAtoms.PopulationBell.Source.valid`

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.valid.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) {T : ι → PhyslibQuantumMechanics.Fine.Table}
  (h : ∀ (i : ι), 0 < S.weight i → PhyslibQuantumMechanics.Fine.Valid (T i)) :
  PhyslibQuantumMechanics.Fine.Valid (S.mix T)
```

Hypotheses:

- `h : ∀ (i : ι), 0 < S.weight i → PhyslibQuantumMechanics.Fine.Valid (T i)`

### `PhyslibColdAtoms.PopulationBell.Source.noSignalling`

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.noSignalling.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) {T : ι → PhyslibQuantumMechanics.Fine.Table}
  (h : ∀ (i : ι), 0 < S.weight i → PhyslibQuantumMechanics.Fine.NoSignalling (T i)) :
  PhyslibQuantumMechanics.Fine.NoSignalling (S.mix T)
```

Hypotheses:

- `h : ∀ (i : ι), 0 < S.weight i → PhyslibQuantumMechanics.Fine.NoSignalling (T i)`

### `PhyslibColdAtoms.PopulationBell.Source.score_le`

An upper bound may vary from sector to sector.

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.score_le.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) {T : ι → PhyslibQuantumMechanics.Fine.Table}
  {m : ι → ℝ} {x y : Bool}
  (h : ∀ (i : ι), 0 < S.weight i → |PhyslibQuantumMechanics.Fine.score (T i) x y| ≤ m i) :
  |PhyslibQuantumMechanics.Fine.score (S.mix T) x y| ≤ ∑ i, S.weight i * m i
```

Hypotheses:

- `h : ∀ (i : ι), 0 < S.weight i → |PhyslibQuantumMechanics.Fine.score (T i) x y| ≤ m i`

### `PhyslibColdAtoms.PopulationBell.Source.score_le_const`

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.score_le_const.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) {T : ι → PhyslibQuantumMechanics.Fine.Table}
  {M : ℝ} {x y : Bool}
  (h : ∀ (i : ι), 0 < S.weight i → |PhyslibQuantumMechanics.Fine.score (T i) x y| ≤ M) :
  |PhyslibQuantumMechanics.Fine.score (S.mix T) x y| ≤ M
```

Hypotheses:

- `h : ∀ (i : ι), 0 < S.weight i → |PhyslibQuantumMechanics.Fine.score (T i) x y| ≤ M`

### `PhyslibColdAtoms.PopulationBell.Source.score_eq_iff`

Saturating the average of absolute bounds requires one common sign
on the support. Zero-weight labels impose no condition.

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.score_eq_iff.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) {T : ι → PhyslibQuantumMechanics.Fine.Table}
  {m : ι → ℝ} {x y : Bool}
  (h : ∀ (i : ι), 0 < S.weight i → |PhyslibQuantumMechanics.Fine.score (T i) x y| ≤ m i) :
  |PhyslibQuantumMechanics.Fine.score (S.mix T) x y| = ∑ i, S.weight i * m i ↔
    (∀ (i : ι), 0 < S.weight i → PhyslibQuantumMechanics.Fine.score (T i) x y = m i) ∨
      ∀ (i : ι), 0 < S.weight i → PhyslibQuantumMechanics.Fine.score (T i) x y = -m i
```

Hypotheses:

- `h : ∀ (i : ι), 0 < S.weight i → |PhyslibQuantumMechanics.Fine.score (T i) x y| ≤ m i`

### `PhyslibColdAtoms.PopulationBell.Source.local_of_local`

Mixing over populations cannot turn local sectors into a violation.

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.local_of_local.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) {T : ι → PhyslibQuantumMechanics.Fine.Table}
  (h : ∀ (i : ι), 0 < S.weight i → T i ∈ PhyslibQuantumMechanics.Fine.localPolytope) :
  S.mix T ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `h : ∀ (i : ι), 0 < S.weight i → T i ∈ PhyslibQuantumMechanics.Fine.localPolytope`

### `PhyslibColdAtoms.PopulationBell.Source.mass`

Probability that the two counts pass a specified test. A test on a
single local count can ignore its other argument.

```lean
def PhyslibColdAtoms.PopulationBell.Source.mass.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) (keep : ℕ → ℕ → Bool) : ℝ
```

Definition:

```lean
def mass (keep : ℕ → ℕ → Bool) : ℝ :=
  ∑ i, if keep (S.left i) (S.right i) then S.weight i else 0
```

### `PhyslibColdAtoms.PopulationBell.Source.herald`

A joint count announcement before the settings may define a trial.
All accepted trials remain in the table.

```lean
def PhyslibColdAtoms.PopulationBell.Source.herald.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) (keep : ℕ → ℕ → Bool) (h : 0 < S.mass keep) :
  PhyslibColdAtoms.PopulationBell.Source ι
```

Definition:

```lean
def herald (keep : ℕ → ℕ → Bool) (h : 0 < S.mass keep) : Source ι where
  left := S.left
  right := S.right
  weight i := (if keep (S.left i) (S.right i) then S.weight i else 0) / S.mass keep
  nonneg i := div_nonneg (by split <;> simp [S.nonneg]) h.le
  total := by rw [← Finset.sum_div, ← mass, div_self h.ne']
```

### `PhyslibColdAtoms.PopulationBell.Source.herald_mix`

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.herald_mix.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) (keep : ℕ → ℕ → Bool) (h : 0 < S.mass keep)
  (T : ι → PhyslibQuantumMechanics.Fine.Table) (x y a b : Bool) :
  (S.herald keep h).mix T x y a b =
    (∑ i, if keep (S.left i) (S.right i) = true then S.weight i * T i x y a b else 0) / S.mass keep
```

Hypotheses:

- `h : 0 < S.mass keep`

### `PhyslibColdAtoms.PopulationBell.Source.herald_local`

Every setting-independent count filter preserves locality for a
local source, even if passing depends on both populations.

```lean
theorem PhyslibColdAtoms.PopulationBell.Source.herald_local.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.PopulationBell.Source ι) {T : ι → PhyslibQuantumMechanics.Fine.Table}
  (keep : ℕ → ℕ → Bool) (h : 0 < S.mass keep)
  (hl : ∀ (i : ι), 0 < S.weight i → T i ∈ PhyslibQuantumMechanics.Fine.localPolytope) :
  (S.herald keep h).mix T ∈ PhyslibQuantumMechanics.Fine.localPolytope
```

Hypotheses:

- `h : 0 < S.mass keep`
- `hl : ∀ (i : ι), 0 < S.weight i → T i ∈ PhyslibQuantumMechanics.Fine.localPolytope`
