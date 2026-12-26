# Damping and noise with a finite step

Module `PhyslibColdAtoms.Simulation.LinearDamping`, source [`PhyslibColdAtoms/Simulation/LinearDamping.lean`](../../../PhyslibColdAtoms/Simulation/LinearDamping.lean).

## Overview

One linear amplitude with damping and thermal noise obeys `dx = -x ds + √2 dW`, in units in which
its variance in equilibrium is `1`. A program replaces it by steps `x ↦ a x + b ξ`, `ξ` a fresh
random number of variance `1`. The noise is right and the damping is right, and still the
equilibrium of the steps is not that of the equation: it has the variance `b²/(1 - a²)`.

`s` is the length of the step in units of the damping time. Convergence to equilibrium requires
`|a| < 1`, hence `0 < s < 2` for Euler and Heun, and `s > 0` for implicit midpoint and the exact step.

| Step | `a` | `b²` | Variance in equilibrium |
|---|---|---|---|
| Euler | `1 - s` | `2s` | `1/(1 - s/2)`, too hot, first order |
| Heun, same noise in both stages | `1 - s + s²/2` | `2s(1 - s/2)²` | `1/(1 + s²/(4 - 2s))`, too cold, second order |
| Implicit midpoint | `(1 - s/2)/(1 + s/2)` | `2s/(1 + s/2)²` | `1` for every `s > 0` |
| Exact | `e^{-s}` | `1 - e^{-2s}` | `1` for every `s > 0` |

## Key results

* `variance_step`, `tendsto_variance` : the variance after a step, and its limit.
* `euler_variance`, `heun_variance`, `midpoint_variance`, `exact_variance` : the table.
* `heun_error` : the relative error of Heun's step lies between `s²/4` and `s²/3` for `s ≤ 1/2`
  (before division by one plus itself).
* `variance_convergence` : how fast the equilibrium is reached.

An amplitude in a gas is linear only for small departures; this is the bias of the step alone.

### `PhyslibColdAtoms.Simulation.variance_step`

Variance after one step.

```lean
theorem PhyslibColdAtoms.Simulation.variance_step.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {X ξ : Ω → ℝ}
  (hX : MeasureTheory.MemLp X 2 P) (hξ : MeasureTheory.MemLp ξ 2 P)
  (h : ProbabilityTheory.IndepFun X ξ P) (h1 : ProbabilityTheory.variance ξ P = 1) (a b : ℝ) :
  ProbabilityTheory.variance (fun ω => a * X ω + b * ξ ω) P =
    a ^ 2 * ProbabilityTheory.variance X P + b ^ 2
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hX : MeasureTheory.MemLp X 2 P`
- `hξ : MeasureTheory.MemLp ξ 2 P`
- `h : ProbabilityTheory.IndepFun X ξ P`
- `h1 : ProbabilityTheory.variance ξ P = 1`

### `PhyslibColdAtoms.Simulation.varAfter`

Variance after `n` steps, starting from `v`.

```lean
def PhyslibColdAtoms.Simulation.varAfter (a b v : ℝ) : ℕ → ℝ
```

Definition:

```lean
def varAfter (a b v : ℝ) : ℕ → ℝ
  | 0 => v
  | n + 1 => a ^ 2 * varAfter a b v n + b ^ 2
```

### `PhyslibColdAtoms.Simulation.variance_convergence`

**The departure from equilibrium shrinks by `a²` in every step.**

```lean
theorem PhyslibColdAtoms.Simulation.variance_convergence {a b v : ℝ} (h : a ^ 2 ≠ 1) (n : ℕ) :
  PhyslibColdAtoms.Simulation.varAfter a b v n - b ^ 2 / (1 - a ^ 2) =
    (a ^ 2) ^ n * (v - b ^ 2 / (1 - a ^ 2))
```

Hypotheses:

- `h : a ^ 2 ≠ 1`

### `PhyslibColdAtoms.Simulation.tendsto_variance`

**Equilibrium of the steps**: the variance `b²/(1 - a²)`, reached from every start.

```lean
theorem PhyslibColdAtoms.Simulation.tendsto_variance {a b v : ℝ} (h : a ^ 2 < 1) :
  Filter.Tendsto (PhyslibColdAtoms.Simulation.varAfter a b v) Filter.atTop
    (nhds (b ^ 2 / (1 - a ^ 2)))
```

Hypotheses:

- `h : a ^ 2 < 1`

## The four steps

### `PhyslibColdAtoms.Simulation.euler_variance`

Euler's step is too hot.

```lean
theorem PhyslibColdAtoms.Simulation.euler_variance {s : ℝ} (hs : 0 < s) (h2 : s < 2) :
  √(2 * s) ^ 2 / (1 - (1 - s) ^ 2) = 1 / (1 - s / 2)
```

Hypotheses:

- `hs : 0 < s`
- `h2 : s < 2`

### `PhyslibColdAtoms.Simulation.heun_variance`

Heun's step with the same noise in both stages is too cold.

```lean
theorem PhyslibColdAtoms.Simulation.heun_variance {s : ℝ} (hs : 0 < s) (h2 : s < 2) :
  (√(2 * s) * (1 - s / 2)) ^ 2 / (1 - (1 - s + s ^ 2 / 2) ^ 2) = 1 / (1 + s ^ 2 / (4 - 2 * s))
```

Hypotheses:

- `hs : 0 < s`
- `h2 : s < 2`

### `PhyslibColdAtoms.Simulation.midpoint_variance`

The implicit midpoint step has the right equilibrium for every step length.

```lean
theorem PhyslibColdAtoms.Simulation.midpoint_variance {s : ℝ} (hs : 0 < s) :
  (√(2 * s) / (1 + s / 2)) ^ 2 / (1 - ((1 - s / 2) / (1 + s / 2)) ^ 2) = 1
```

Hypotheses:

- `hs : 0 < s`

### `PhyslibColdAtoms.Simulation.exact_variance`

So does the exact step.

```lean
theorem PhyslibColdAtoms.Simulation.exact_variance {s : ℝ} (hs : 0 < s) :
  √(1 - Real.exp (-(2 * s))) ^ 2 / (1 - Real.exp (-s) ^ 2) = 1
```

Hypotheses:

- `hs : 0 < s`

### `PhyslibColdAtoms.Simulation.midpoint_sq_lt_one`

The midpoint step damps, however long it is.

```lean
theorem PhyslibColdAtoms.Simulation.midpoint_sq_lt_one {s : ℝ} (hs : 0 < s) :
  ((1 - s / 2) / (1 + s / 2)) ^ 2 < 1
```

Hypotheses:

- `hs : 0 < s`

### `PhyslibColdAtoms.Simulation.heun_sq_lt_one_iff`

Heun's step damps for `s < 2`, and only there.

```lean
theorem PhyslibColdAtoms.Simulation.heun_sq_lt_one_iff {s : ℝ} (hs : 0 < s) :
  (1 - s + s ^ 2 / 2) ^ 2 < 1 ↔ s < 2
```

Hypotheses:

- `hs : 0 < s`

### `PhyslibColdAtoms.Simulation.heun_error`

**Size of the error of Heun's step**: second order, `s²/4` to `s²/3` for `s ≤ 1/2`. The
variance is `1/(1 + e)` with this `e`.

```lean
theorem PhyslibColdAtoms.Simulation.heun_error {s : ℝ} (hs : 0 < s) (h2 : s ≤ 1 / 2) :
  s ^ 2 / 4 ≤ s ^ 2 / (4 - 2 * s) ∧ s ^ 2 / (4 - 2 * s) ≤ s ^ 2 / 3
```

Hypotheses:

- `hs : 0 < s`
- `h2 : s ≤ 1 / 2`

### `PhyslibColdAtoms.Simulation.heun_step_le`

**Step for a wanted accuracy.** A relative error of at most `ε` in the variance needs
`s ≤ √(4ε)` with Heun's step, up to the higher order: `s²/4 ≤ e` for the `e` of `heun_error`. The
midpoint and the exact step have no such limit.

```lean
theorem PhyslibColdAtoms.Simulation.heun_step_le {s ε : ℝ} (hs : 0 < s) (h2 : s < 2)
  (h : s ^ 2 / (4 - 2 * s) ≤ ε) : s ≤ √(4 * ε)
```

Hypotheses:

- `hs : 0 < s`
- `h2 : s < 2`
- `h : s ^ 2 / (4 - 2 * s) ≤ ε`
