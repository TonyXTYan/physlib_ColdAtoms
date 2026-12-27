# A photon count bound for a moving atom

Module `PhyslibColdAtoms.Trap.RecoilFlux`, source [`PhyslibColdAtoms/Trap/RecoilFlux.lean`](../../../PhyslibColdAtoms/Trap/RecoilFlux.lean).

## Overview

When each photon changes the velocity, the next emission rate can depend
on the entire past. Let `p n t` be the chance of at least `n` completed
cycles by time `t`. Only paths with exactly `n` cycles can cross into level
`n+1` in one jump. Bounding that flow by the maximum rate times the mass
of level `n` bounds every count tail by the corresponding Poisson tail.

## Key results

* `BoundedFlux.le_poisson` gives the comparison for every level and time.
* `poisson_flux` attains equality at the constant maximum rate.
* `benchmark_tail_sharp` gives less than 0.000372 chance of at least
  76 completed cycles in 50 lifetimes at a rate of at most one per lifetime.
* `benchmark_range` also gives a lower bound at constant unit rate.

## Hypotheses

Start with no completed cycles. Use continuous count tails and a
differentiable forward equation in the open time interval. The flux
bound is on each level separately. A bound on the unconditional mean
rate alone would not suffice. No independence of waits or marks is used.

### `PhyslibColdAtoms.Doppler.Recoil.BoundedFlux`

Sufficient inequalities for level-crossing probabilities up to time
`T`. The upper derivative at level `k+1` is the rate cap times the mass
between successive tails.

```lean
structure PhyslibColdAtoms.Doppler.Recoil.BoundedFlux (p : ℕ → ℝ → ℝ) (Λ T : ℝ) : Prop
```

Definition:

```lean
structure BoundedFlux (p : ℕ → ℝ → ℝ) (Λ T : ℝ) : Prop where
  /-- The probability of a nonnegative count is at most one. -/
  base : ∀ t ∈ Icc 0 T, p 0 t ≤ 1
  /-- All positive levels start empty. -/
  start : ∀ k, p (k + 1) 0 ≤ 0
  /-- The probability of reaching a level has no jump in time. -/
  continuous : ∀ k, ContinuousOn (p (k + 1)) (Icc 0 T)
  /-- A path at level k can leave it at rate at most Λ. -/
  flow : ∀ k t, t ∈ Ioo 0 T →
    ∃ r, HasDerivAt (p (k + 1)) r t ∧ r ≤ Λ * (p k t - p (k + 1) t)
```

### `PhyslibColdAtoms.Doppler.Recoil.poissonTail`

Probability of at least n counts for a Poisson law with mean x ≥ 0.

```lean
def PhyslibColdAtoms.Doppler.Recoil.poissonTail (n : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
def poissonTail (n : ℕ) (x : ℝ) : ℝ :=
  1 - Real.exp (-x) * ∑ j ∈ Finset.range n, x ^ j / j.factorial
```

### `PhyslibColdAtoms.Doppler.Recoil.poissonTail_eq`

The finite expression computes the tail of Mathlib's Poisson measure.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.poissonTail_eq (n : ℕ) (x : NNReal) :
  PhyslibColdAtoms.Doppler.Recoil.poissonTail n ↑x =
    (ProbabilityTheory.poissonMeasure x).real {k | n ≤ k}
```

### `PhyslibColdAtoms.Doppler.Recoil.poissonTail_zero`

Every count is nonnegative.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.poissonTail_zero (x : ℝ) :
  PhyslibColdAtoms.Doppler.Recoil.poissonTail 0 x = 1
```

### `PhyslibColdAtoms.Doppler.Recoil.poissonTail_initial`

With mean zero, no cycles have occurred.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.poissonTail_initial (n : ℕ) :
  PhyslibColdAtoms.Doppler.Recoil.poissonTail (n + 1) 0 = 0
```

### `PhyslibColdAtoms.Doppler.Recoil.poisson_deriv`

For fixed intensity the crossing flux is exactly the rate times
the probability of the preceding level.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.poisson_deriv (k : ℕ) (Λ t : ℝ) :
  HasDerivAt (fun s => PhyslibColdAtoms.Doppler.Recoil.poissonTail (k + 1) (Λ * s))
    (Λ *
      (PhyslibColdAtoms.Doppler.Recoil.poissonTail k (Λ * t) -
        PhyslibColdAtoms.Doppler.Recoil.poissonTail (k + 1) (Λ * t)))
    t
```

### `PhyslibColdAtoms.Doppler.Recoil.poisson_flux`

The constant-rate law satisfies all the conditions at equality.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.poisson_flux (Λ T : ℝ) :
  PhyslibColdAtoms.Doppler.Recoil.BoundedFlux
    (fun n t => PhyslibColdAtoms.Doppler.Recoil.poissonTail n (Λ * t)) Λ T
```

### `PhyslibColdAtoms.Doppler.Recoil.flux_comparison`

If a difference of two crossing probabilities starts nonpositive
and has derivative at most −Λ times itself, it remains nonpositive.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.flux_comparison {f : ℝ → ℝ} {Λ T t : ℝ}
  (hc : ContinuousOn f (Set.Icc 0 T)) (h0 : f 0 ≤ 0)
  (hd : ∀ s ∈ Set.Ioo 0 T, ∃ r, HasDerivAt f r s ∧ r ≤ -Λ * f s) (ht : t ∈ Set.Icc 0 T) : f t ≤ 0
```

Hypotheses:

- `hc : ContinuousOn f (Set.Icc 0 T)`
- `h0 : f 0 ≤ 0`
- `hd : ∀ s ∈ Set.Ioo 0 T, ∃ r, HasDerivAt f r s ∧ r ≤ -Λ * f s`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibColdAtoms.Doppler.Recoil.BoundedFlux.le_poisson`

A process with bounded crossing flux is stochastically dominated
by a Poisson count at the maximum rate.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.BoundedFlux.le_poisson {p : ℕ → ℝ → ℝ} {Λ T t : ℝ}
  (h : PhyslibColdAtoms.Doppler.Recoil.BoundedFlux p Λ T) (hΛ : 0 ≤ Λ) (n : ℕ)
  (ht : t ∈ Set.Icc 0 T) : p n t ≤ PhyslibColdAtoms.Doppler.Recoil.poissonTail n (Λ * t)
```

Hypotheses:

- `h : PhyslibColdAtoms.Doppler.Recoil.BoundedFlux p Λ T`
- `hΛ : 0 ≤ Λ`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibColdAtoms.Doppler.Recoil.poissonTail_geometric`

For a threshold above the mean, the first term of the Poisson
tail times a geometric correction bounds the full tail. This avoids
subtracting nearly equal numbers at very small probabilities.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.poissonTail_geometric {x : ℝ} (hx : 0 ≤ x) {n : ℕ}
  (hn : x < ↑n + 1) :
  PhyslibColdAtoms.Doppler.Recoil.poissonTail n x ≤
    Real.exp (-x) * x ^ n / ↑n.factorial * (1 - x / (↑n + 1))⁻¹
```

Hypotheses:

- `hx : 0 ≤ x`
- `hn : x < ↑n + 1`

### `PhyslibColdAtoms.Doppler.Recoil.benchmark_tail_sharp`

The exact worst-case crossing probability for 76 counts in 50
lifetimes is less than 0.000372. Only an upper bound on e is needed.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.benchmark_tail_sharp {p : ℕ → ℝ → ℝ}
  (h : PhyslibColdAtoms.Doppler.Recoil.BoundedFlux p 1 50) : p 76 50 < 372 / 1000000
```

Hypotheses:

- `h : PhyslibColdAtoms.Doppler.Recoil.BoundedFlux p 1 50`

### `PhyslibColdAtoms.Doppler.Recoil.benchmark_range`

The Poisson tail governing the general bound lies in an interval
of width one in ten million.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.benchmark_range :
  3719 / 10000000 < PhyslibColdAtoms.Doppler.Recoil.poissonTail 76 50 ∧
    PhyslibColdAtoms.Doppler.Recoil.poissonTail 76 50 < 372 / 1000000
```

### `PhyslibColdAtoms.Doppler.Recoil.benchmark_tail`

A budget of three in a thousand suffices for 76 or more cycles.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.benchmark_tail {p : ℕ → ℝ → ℝ}
  (h : PhyslibColdAtoms.Doppler.Recoil.BoundedFlux p 1 50) : p 76 50 < 3 / 1000
```

Hypotheses:

- `h : PhyslibColdAtoms.Doppler.Recoil.BoundedFlux p 1 50`
