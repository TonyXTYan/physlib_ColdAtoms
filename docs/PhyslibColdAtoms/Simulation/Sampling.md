# How many runs a mean needs

Module `PhyslibColdAtoms.Simulation.Sampling`, source [`PhyslibColdAtoms/Simulation/Sampling.lean`](../../../PhyslibColdAtoms/Simulation/Sampling.lean).

## Overview

A stochastic simulation gives one possible history per run. Means over `R` independent runs scatter
by `√(v/R)`, `v` the variance of one run. For a quantity per atom, `v` itself falls like `1/N` if
the atoms are nearly independent. The number of runs for a wanted accuracy then falls with the
number of atoms, and pays for one power of `N` in the cost of a run.

## Key results

* `variance_mean` : the variance of the mean is `v/R`.
* `prob_mean_ge` : the mean is off by `ε` or more with probability at most `v/(R ε²)`.
* `runs_enough` : `R ≥ v/(δ ε²)` runs are off by less than `ε` with probability at least `1 - δ`.
* `total_cost_le` : if one run costs at most `K N^a` and `v ≤ c/N`, then runs of a total cost of at
  most `K (c/(δ ε²)) N^{a-1} + K N^a` are enough.

The bound `v ≤ c/N` is a hypothesis. It fails for the number of atoms in a condensate near its
onset, whose fluctuations do not average out in a larger gas in this way.

### `PhyslibColdAtoms.Simulation.runMean`

Mean over the runs.

```lean
def PhyslibColdAtoms.Simulation.runMean.{u_1} {Ω : Type u_1} {R : ℕ} (X : Fin R → Ω → ℝ) (ω : Ω) : ℝ
```

Definition:

```lean
noncomputable def runMean (X : Fin R → Ω → ℝ) (ω : Ω) : ℝ := (R : ℝ)⁻¹ * ∑ i, X i ω
```

### `PhyslibColdAtoms.Simulation.memLp_runMean`

```lean
theorem PhyslibColdAtoms.Simulation.memLp_runMean.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {R : ℕ} {X : Fin R → Ω → ℝ}
  (hX : ∀ (i : Fin R), MeasureTheory.MemLp (X i) 2 P) :
  MeasureTheory.MemLp (PhyslibColdAtoms.Simulation.runMean X) 2 P
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hX : ∀ (i : Fin R), MeasureTheory.MemLp (X i) 2 P`

### `PhyslibColdAtoms.Simulation.variance_mean`

**Variance of the mean over `R` independent runs.**

```lean
theorem PhyslibColdAtoms.Simulation.variance_mean.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {R : ℕ} {X : Fin R → Ω → ℝ}
  {v : ℝ} (hR : R ≠ 0) (hX : ∀ (i : Fin R), MeasureTheory.MemLp (X i) 2 P)
  (hi : Pairwise fun i j => ProbabilityTheory.IndepFun (X i) (X j) P)
  (hv : ∀ (i : Fin R), ProbabilityTheory.variance (X i) P = v) :
  ProbabilityTheory.variance (PhyslibColdAtoms.Simulation.runMean X) P = v / ↑R
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hR : R ≠ 0`
- `hX : ∀ (i : Fin R), MeasureTheory.MemLp (X i) 2 P`
- `hi : Pairwise fun i j => ProbabilityTheory.IndepFun (X i) (X j) P`
- `hv : ∀ (i : Fin R), ProbabilityTheory.variance (X i) P = v`

### `PhyslibColdAtoms.Simulation.mean_runMean`

```lean
theorem PhyslibColdAtoms.Simulation.mean_runMean.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {R : ℕ} {X : Fin R → Ω → ℝ}
  {m : ℝ} (hR : R ≠ 0) (hX : ∀ (i : Fin R), MeasureTheory.MemLp (X i) 2 P)
  (hm : ∀ (i : Fin R), ∫ (ω : Ω), X i ω ∂P = m) :
  ∫ (ω : Ω), PhyslibColdAtoms.Simulation.runMean X ω ∂P = m
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hR : R ≠ 0`
- `hX : ∀ (i : Fin R), MeasureTheory.MemLp (X i) 2 P`
- `hm : ∀ (i : Fin R), ∫ (ω : Ω), X i ω ∂P = m`

### `PhyslibColdAtoms.Simulation.prob_mean_ge`

**Probability of a large error** (Chebyshev).

```lean
theorem PhyslibColdAtoms.Simulation.prob_mean_ge.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {R : ℕ} {X : Fin R → Ω → ℝ}
  {v m ε : ℝ} (hR : R ≠ 0) (hX : ∀ (i : Fin R), MeasureTheory.MemLp (X i) 2 P)
  (hi : Pairwise fun i j => ProbabilityTheory.IndepFun (X i) (X j) P)
  (hv : ∀ (i : Fin R), ProbabilityTheory.variance (X i) P = v)
  (hm : ∀ (i : Fin R), ∫ (ω : Ω), X i ω ∂P = m) (hε : 0 < ε) :
  P {ω | ε ≤ |PhyslibColdAtoms.Simulation.runMean X ω - m|} ≤ ENNReal.ofReal (v / (↑R * ε ^ 2))
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hR : R ≠ 0`
- `hX : ∀ (i : Fin R), MeasureTheory.MemLp (X i) 2 P`
- `hi : Pairwise fun i j => ProbabilityTheory.IndepFun (X i) (X j) P`
- `hv : ∀ (i : Fin R), ProbabilityTheory.variance (X i) P = v`
- `hm : ∀ (i : Fin R), ∫ (ω : Ω), X i ω ∂P = m`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Simulation.runs_enough`

**Runs that are enough** for the error `ε` with probability `1 - δ`.

```lean
theorem PhyslibColdAtoms.Simulation.runs_enough.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {R : ℕ} {X : Fin R → Ω → ℝ}
  {v m ε «δ» : ℝ} (hR : R ≠ 0) (hX : ∀ (i : Fin R), MeasureTheory.MemLp (X i) 2 P)
  (hi : Pairwise fun i j => ProbabilityTheory.IndepFun (X i) (X j) P)
  (hv : ∀ (i : Fin R), ProbabilityTheory.variance (X i) P = v)
  (hm : ∀ (i : Fin R), ∫ (ω : Ω), X i ω ∂P = m) (hε : 0 < ε) (hδ : 0 < «δ»)
  (h : v / («δ» * ε ^ 2) ≤ ↑R) :
  P {ω | ε ≤ |PhyslibColdAtoms.Simulation.runMean X ω - m|} ≤ ENNReal.ofReal «δ»
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hR : R ≠ 0`
- `hX : ∀ (i : Fin R), MeasureTheory.MemLp (X i) 2 P`
- `hi : Pairwise fun i j => ProbabilityTheory.IndepFun (X i) (X j) P`
- `hv : ∀ (i : Fin R), ProbabilityTheory.variance (X i) P = v`
- `hm : ∀ (i : Fin R), ∫ (ω : Ω), X i ω ∂P = m`
- `hε : 0 < ε`
- `hδ : 0 < «δ»`
- `h : v / («δ» * ε ^ 2) ≤ ↑R`

### `PhyslibColdAtoms.Simulation.total_cost_le`

**Cost of the mean as the gas grows.** One run costs `C ≤ K N^a`, one run scatters by
`v ≤ c/N`, and `⌈v/(δε²)⌉` runs are made. The first term, all but the last run, has the exponent
`a - 1`.

```lean
theorem PhyslibColdAtoms.Simulation.total_cost_le {v ε N K a c «δ» C : ℝ} (hN : 0 < N) (hC0 : 0 ≤ C)
  (hC : C ≤ K * N ^ a) (hv0 : 0 ≤ v) (hv : v ≤ c / N) (hε : 0 < ε) (hδ : 0 < «δ») :
  ↑⌈v / («δ» * ε ^ 2)⌉₊ * C ≤ K * (c / («δ» * ε ^ 2)) * N ^ (a - 1) + K * N ^ a
```

Hypotheses:

- `hN : 0 < N`
- `hC0 : 0 ≤ C`
- `hC : C ≤ K * N ^ a`
- `hv0 : 0 ≤ v`
- `hv : v ≤ c / N`
- `hε : 0 < ε`
- `hδ : 0 < «δ»`
