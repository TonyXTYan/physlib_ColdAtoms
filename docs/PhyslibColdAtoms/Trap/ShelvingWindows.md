# A two-gate record with shelving and momentum transfer

Module `PhyslibColdAtoms.Trap.ShelvingWindows`, source [`PhyslibColdAtoms/Trap/ShelvingWindows.lean`](../../../PhyslibColdAtoms/Trap/ShelvingWindows.lean).

## Overview

The gap between live intervals propagates the whole ensemble. No
preparation is repeated between gates. Recoil can alter the detuning
and subsequent excitation after any bright, leakage or return event.

## Key results

* `pair_bound` charges return over the whole observation and background
  only during the two live gates.
* `benchmark_stationary` starts in the internal stationary state at
  the nominal detuning with a specified momentum label. It gives a
  lower bound uniform in the three recoil laws.

## Hypotheses

Only the bright channel is detected. The detector has fixed efficiency
in each live gate with independent Poisson background of constant rate.
The benchmark uses 20, 10 and 20 lifetimes for the three intervals.
It places no stationarity condition on the moving atom after preparation.

### `PhyslibColdAtoms.Doppler.ShelvingMotion.pair`

Conditional state for two empty windows of duration T and U
separated by an unobserved gap of duration G.

```lean
def PhyslibColdAtoms.Doppler.ShelvingMotion.pair {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Γ Δ Ω β κ η b T G U : ℝ)
  (x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat
```

Definition:

```lean
def pair (P : Model σ) (Γ Δ Ω β κ η b T G U : ℝ) (x : E) : E :=
  flow P Γ Δ Ω β κ η b U (flow P Γ Δ Ω β κ 0 0 G (flow P Γ Δ Ω β κ η b T x))
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.pair_bound`

Any initially dark population that never returned and saw no
background ensures a silent record, irrespective of subsequent recoil.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.pair_bound {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Δ Ω : ℝ) {Γ β κ η T U G : ℝ} (hΓ : 0 ≤ Γ)
  (hβ : β ∈ Set.Icc 0 1) (hκ : 0 ≤ κ) (hη : η ≤ 1) (b : ℝ) (hT : 0 ≤ T) (hG : 0 ≤ G) (hU : 0 ≤ U)
  {x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat}
  (hx : ∀ (i : σ), Matrix.PosSemidef (x i)) :
  PhyslibColdAtoms.Doppler.ShelvingMotion.weight x * Real.exp (-κ * (T + G + U) - b * (T + U)) ≤
    PhyslibColdAtoms.Doppler.ShelvingMotion.mass
      (PhyslibColdAtoms.Doppler.ShelvingMotion.pair P Γ Δ Ω β κ η b T G U x)
```

Hypotheses:

- `hΓ : 0 ≤ Γ`
- `hβ : β ∈ Set.Icc 0 1`
- `hκ : 0 ≤ κ`
- `hη : η ≤ 1`
- `hT : 0 ≤ T`
- `hG : 0 ≤ G`
- `hU : 0 ≤ U`
- `hx : ∀ (i : σ), Matrix.PosSemidef (x i)`

### `PhyslibColdAtoms.Doppler.ShelvingMotion.empty`

Unit linewidth, one per cent leakage, return and background.

```lean
def PhyslibColdAtoms.Doppler.ShelvingMotion.empty {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Δ Ω η : ℝ)
  (x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat) :
  σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat
```

Definition:

```lean
def empty (P : Model σ) (Δ Ω η : ℝ) (x : E) : E :=
  pair P 1 Δ Ω (1/100) (1/100) η (1/100) 20 10 20 x
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.benchmark`

Uniform lower bound for all detunings and Rabi frequencies,
provided the initial dark weight is 25/99.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.benchmark {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Δ Ω η : ℝ) (hη : η ≤ 1)
  {x : σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat}
  (hx : ∀ (i : σ), Matrix.PosSemidef (x i))
  (hd : ∑ i, PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark (x i) = 25 / 99) :
  10261 / 100000 <
    PhyslibColdAtoms.Doppler.ShelvingMotion.mass
      (PhyslibColdAtoms.Doppler.ShelvingMotion.empty P Δ Ω η x)
```

Hypotheses:

- `hη : η ≤ 1`
- `hx : ∀ (i : σ), Matrix.PosSemidef (x i)`
- `hd : ∑ i, PhyslibQuantumMechanics.AtomicPhysics.Shelving.dark (x i) = 25 / 99`

### `PhyslibColdAtoms.Doppler.ShelvingMotion.initial`

Internal state prepared at the nominal detuning, concentrated at i.

```lean
def PhyslibColdAtoms.Doppler.ShelvingMotion.initial {σ : Type} [DecidableEq σ] (i : σ) (Ω : ℝ) :
  σ → PhyslibQuantumMechanics.AtomicPhysics.Shelving.Mat
```

Definition:

```lean
def initial (i : σ) (Ω : ℝ) : E := fun j =>
  if j = i then stationary 1 (-1/2) Ω (1/100) (1/100) else 0
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.initial_positive`

Localising the stationary internal state preserves positivity.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.initial_positive {σ : Type} [DecidableEq σ] (i : σ) (Ω : ℝ)
  (j : σ) : Matrix.PosSemidef (PhyslibColdAtoms.Doppler.ShelvingMotion.initial i Ω j)
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.initial_mass`

The prepared ensemble has unit trace.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.initial_mass {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ)
  (Ω : ℝ) :
  PhyslibColdAtoms.Doppler.ShelvingMotion.mass
      (PhyslibColdAtoms.Doppler.ShelvingMotion.initial i Ω) =
    1
```

### `PhyslibColdAtoms.Doppler.ShelvingMotion.benchmark_stationary`

A stationary internal preparation gives a uniform silence bound over all recoil tables.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.benchmark_stationary {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) {η : ℝ} [DecidableEq σ] (i : σ) {Ω : ℝ}
  (hΩ : Ω ^ 2 = 25 / 12) (hη : η ≤ 1) :
  10261 / 100000 <
    PhyslibColdAtoms.Doppler.ShelvingMotion.mass
      (PhyslibColdAtoms.Doppler.ShelvingMotion.empty P (-1 / 2) Ω η
        (PhyslibColdAtoms.Doppler.ShelvingMotion.initial i Ω))
```

Hypotheses:

- `hΩ : Ω ^ 2 = 25 / 12`
- `hη : η ≤ 1`

### `PhyslibColdAtoms.Doppler.ShelvingMotion.mass_empty_le_one`

The two live gates with the intervening gap give at most unit mass.

```lean
theorem PhyslibColdAtoms.Doppler.ShelvingMotion.mass_empty_le_one {σ : Type} [Fintype σ]
  (P : PhyslibColdAtoms.Doppler.ShelvingMotion.Model σ) (Δ Ω : ℝ) {η : ℝ} [DecidableEq σ] (i : σ)
  (hη : η ∈ Set.Icc 0 1) :
  PhyslibColdAtoms.Doppler.ShelvingMotion.mass
      (PhyslibColdAtoms.Doppler.ShelvingMotion.empty P Δ Ω η
        (PhyslibColdAtoms.Doppler.ShelvingMotion.initial i Ω)) ≤
    1
```

Hypotheses:

- `hη : η ∈ Set.Icc 0 1`
