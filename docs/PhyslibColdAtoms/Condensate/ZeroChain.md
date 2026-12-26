# Following a zero through a finite chain of intervals

Module `PhyslibColdAtoms.Condensate.ZeroChain`, source [`PhyslibColdAtoms/Condensate/ZeroChain.lean`](../../../PhyslibColdAtoms/Condensate/ZeroChain.lean).

## Overview

Each path uses a local clock from zero to one. Its positions must already
be in common coordinates. If consecutive paths agree at their shared
endpoints, concatenate them on a global clock advancing by one per interval.
The values outside this time range are arbitrary.

For a chain of simple zeros of one field, the correction matrix, centre
and radius may change at every join. Uniqueness applies among paths
remaining inside the certified squares. It requires actual agreement at
the joins, which can be checked separately by a position bound.

## Key results

* `unit_cover` supplies a local time and interval for every global time.
* `chain_continuous` assembles continuous paths without a speed hypothesis.
* `Trajectory.chain` preserves the field equation, orientation and uniqueness.

### `PhyslibColdAtoms.ZeroMotion.unit_cover`

Include both the initial time and the final endpoint.

```lean
theorem PhyslibColdAtoms.ZeroMotion.unit_cover {n : ℕ} {t : ℝ} (hn : 0 < n) (ht : t ∈ Set.Icc 0 ↑n) :
  ∃ i < n, ∃ u ∈ Set.Icc 0 1, t = ↑i + u
```

Hypotheses:

- `hn : 0 < n`
- `ht : t ∈ Set.Icc 0 ↑n`

### `PhyslibColdAtoms.ZeroMotion.chain_continuous`

Joining at a common point is sufficient for continuity. At a shared
integer time the assembled path agrees with both closed intervals.

```lean
theorem PhyslibColdAtoms.ZeroMotion.chain_continuous {n : ℕ} {z : ℕ → ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  (hn : 0 < n) (cont : ∀ i < n, ContinuousOn (z i) (Set.Icc 0 1))
  (meet : ∀ (i : ℕ), i + 1 < n → z i 1 = z (i + 1) 0) :
  ∃ p, ContinuousOn p (Set.Icc 0 ↑n) ∧ ∀ i < n, ∀ u ∈ Set.Icc 0 1, p (↑i + u) = z i u
```

Hypotheses:

- `hn : 0 < n`
- `cont : ∀ i < n, ContinuousOn (z i) (Set.Icc 0 1)`
- `meet : ∀ (i : ℕ), i + 1 < n → z i 1 = z (i + 1) 0`

### `PhyslibColdAtoms.ZeroMotion.Trajectory.chain`

Join a nonempty finite list of certified paths. The spatial
derivative keeps the sign selected on the first interval. Uniqueness
requires only that the other zeros lie in the same local squares.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Trajectory.chain {n : ℕ} {z : ℕ → ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  {F : ℝ → PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {c : ℕ → ℝ → PhyslibColdAtoms.ZeroMotion.Plane}
  {B : ℕ → PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {r : ℕ → ℝ}
  (hn : 0 < n)
  (paths :
    ∀ i < n,
      PhyslibColdAtoms.ZeroMotion.Trajectory (fun u => F (↑i + u)) (c i) (B i) (r i) (Set.Icc 0 1)
        (z i))
  (meet : ∀ (i : ℕ), i + 1 < n → z i 1 = z (i + 1) 0) :
  ∃ p,
    ContinuousOn p (Set.Icc 0 ↑n) ∧
      (∀ i < n, ∀ u ∈ Set.Icc 0 1, p (↑i + u) = z i u) ∧
        (∀ t ∈ Set.Icc 0 ↑n,
            F t (p t) = 0 ∧
              0 <
                PhyslibColdAtoms.ZeroMotion.jacobian (B 0) *
                  PhyslibColdAtoms.ZeroMotion.jacobian (fderiv ℝ (F t) (p t))) ∧
          ∀ (w : ℝ → PhyslibColdAtoms.ZeroMotion.Plane),
            (∀ t ∈ Set.Icc 0 ↑n, F t (w t) = 0) →
              (∀ i < n, ∀ u ∈ Set.Icc 0 1, w (↑i + u) ∈ Metric.closedBall (c i u) (r i)) →
                Set.EqOn w p (Set.Icc 0 ↑n)
```

Hypotheses:

- `hn : 0 < n`
- `paths : ∀ i < n, PhyslibColdAtoms.ZeroMotion.Trajectory (fun u => F (↑i + u)) (c i) (B i) (r i) (Set.Icc 0 1) (z i)`
- `meet : ∀ (i : ℕ), i + 1 < n → z i 1 = z (i + 1) 0`

### `PhyslibColdAtoms.ZeroMotion.translating_chain`

A translating zero realises all the chain hypotheses, with a
different interval origin on each local clock.

```lean
theorem PhyslibColdAtoms.ZeroMotion.translating_chain (n : ℕ) :
  have F := fun t x => x - (t, 0);
  have z := fun i u => (↑i + u, 0);
  (∀ i < n,
      PhyslibColdAtoms.ZeroMotion.Trajectory (fun u => F (↑i + u)) (z i)
        (ContinuousLinearMap.id ℝ PhyslibColdAtoms.ZeroMotion.Plane) 1 (Set.Icc 0 1) (z i)) ∧
    ∀ (i : ℕ), i + 1 < n → z i 1 = z (i + 1) 0
```
