# Optimal CHSH score over all binary count binnings

Module `PhyslibColdAtoms.Measurement.CondensateOptimum`, source [`PhyslibColdAtoms/Measurement/CondensateOptimum.lean`](../../../PhyslibColdAtoms/Measurement/CondensateOptimum.lean).

## Overview

Each local binary channel on parity has an offset and a gain whose
absolute values sum to at most one. In each column of a CHSH expression,
Bob's channel can therefore do at most as well as a constant sign or
a signed copy of the parity. With a constant in either column the score
is at most two. With parity in both columns it obeys the original
four absolute CHSH bounds.

## Key results

* `binned_score_le` bounds every CHSH orientation for arbitrary local
  stochastic functions of setting and count.
* `binned_max` gives the exact maximum, attained by constant bits or
  parity at the calibrated angles.
* `all_binnings_local_iff` gives the threshold for locality of every
  table available from two equatorial settings per site.

The two spin counts at a site sum to its fixed population. The response
may use either count and must assign one bit to every trial.

### `PhyslibColdAtoms.CondensateBell.offset_gain_le`

The offset and gain share a unit bound even for a biased channel.

```lean
theorem PhyslibColdAtoms.CondensateBell.offset_gain_le (D : PhyslibQuantumMechanics.Fine.Response Bool)
  (x : Bool) :
  |PhyslibColdAtoms.CondensateBell.offset D x| + |PhyslibColdAtoms.CondensateBell.gain D x| ≤ 1
```

### `PhyslibColdAtoms.CondensateBell.binned_score_le`

```lean
theorem PhyslibColdAtoms.CondensateBell.binned_score_le {N M : ℕ} {V : ℝ} (hN : 0 < N) (hM : 0 < M)
  (hV : |V| ≤ 1) (φ : ℝ) (α β : Bool → ℝ) (A B : PhyslibQuantumMechanics.Fine.Response ℕ)
  (x y : Bool) :
  |PhyslibQuantumMechanics.Fine.score (PhyslibColdAtoms.CondensateBell.binned N M V φ α β A B) x
        y| ≤
    max 2 (2 * √2 * |V|)
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`
- `hV : |V| ≤ 1`

### `PhyslibColdAtoms.CondensateBell.binned_max`

The sharper of two attainable scores. Below threshold, giving the same
answer for every count attains two. Above threshold, parity is optimal.

```lean
theorem PhyslibColdAtoms.CondensateBell.binned_max {N M : ℕ} {V : ℝ} (hN : 0 < N) (hM : 0 < M)
  (hV : |V| ≤ 1) (φ : ℝ) :
  IsGreatest
    {s |
      ∃ α β A B,
        s =
          |PhyslibQuantumMechanics.Fine.score
              (PhyslibColdAtoms.CondensateBell.binned N M V φ α β A B) false false|}
    (max 2 (2 * √2 * |V|))
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`
- `hV : |V| ≤ 1`

### `PhyslibColdAtoms.CondensateBell.all_binnings_local_iff`

Each pair of settings and each local binary response admits a local
model up to the same threshold as the parity experiment.

```lean
theorem PhyslibColdAtoms.CondensateBell.all_binnings_local_iff {N M : ℕ} {V : ℝ} (hN : 0 < N) (hM : 0 < M)
  (hV : |V| ≤ 1) (φ : ℝ) :
  (∀ (α β : Bool → ℝ) (A B : PhyslibQuantumMechanics.Fine.Response ℕ),
      PhyslibColdAtoms.CondensateBell.binned N M V φ α β A B ∈
        PhyslibQuantumMechanics.Fine.localPolytope) ↔
    √2 * |V| ≤ 1
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`
- `hV : |V| ≤ 1`
