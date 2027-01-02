# Leaving a Doppler interval during an observation

Module `PhyslibColdAtoms.Trap.MovingRecoil`, source [`PhyslibColdAtoms/Trap/MovingRecoil.lean`](../../../PhyslibColdAtoms/Trap/MovingRecoil.lean).

## Overview

Use the dimensionless shift `u = kv/Γ` just after each completed cycle.
A recoil of projected momentum `ħk(a − e)` changes the shift by
`ħk²(a − e)/(mΓ)`, where `a` and `e` are the absorption and emission
direction cosines. The shift stays fixed between jumps. Bounding every
partial sum controls an excursion that later returns to the interval.

## Key results

* `flux_of_intensity` turns a forward equation with a history-dependent
  rate into a bound on all the crossing fluxes.
* `shift_step` and `exit_probability` convert the finite impulse budget
  to a probability of leaving the prescribed speed range.
* `benchmark_exit` bounds the chance of ever exceeding 1/30 of a
  linewidth during 50 lifetimes, starting from rest.
* `benchmark_record_sharp` adds the excursion budget to an upper bound
  for an observation made on paths that stay in range.

## Hypotheses

Use unit count jumps, no external acceleration, and a bound on every
completed-cycle kick. The observation includes any gap between live
windows. The count includes photons missed by a detector. The forward
equation for flux into each count level is a hypothesis. No distribution
of recoil directions is prescribed. With only a deterministic bound on
kicks the estimate also covers all kicks aligned in the same direction.

### `PhyslibColdAtoms.Doppler.Recoil.shift_step`

The dimensionless recoil step from two direction cosines.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.shift_step (ħ k Γ m v x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
  |k * (v + ħ * k * (x - y) / m) / Γ - k * v / Γ| ≤ 2 * |ħ * k ^ 2 / (m * Γ)|
```

Hypotheses:

- `hx : |x| ≤ 1`
- `hy : |y| ≤ 1`

### `PhyslibColdAtoms.Doppler.Recoil.partial_shift`

Maximum displacement after j completed cycles with an arbitrary
choice of directions, even if they depend on the past.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.partial_shift {a : ℝ} {v : ℕ → ℝ} {n : ℕ}
  (hstep : ∀ j < n, |v (j + 1) - v j| ≤ a) {j : ℕ} (hj : j ≤ n) : |v j| ≤ |v 0| + ↑j * a
```

Hypotheses:

- `hstep : ∀ j < n, |v (j + 1) - v j| ≤ a`
- `hj : j ≤ n`

### `PhyslibColdAtoms.Doppler.Recoil.exitSet`

All paths that have left the interval by count n, including those
back inside it at the end. The shift at index zero is the initial shift.

```lean
def PhyslibColdAtoms.Doppler.Recoil.exitSet.{u_1} {Ω : Type u_1} (n : Ω → ℕ) (u : ℕ → Ω → ℝ) (L : ℝ) :
  Set Ω
```

Definition:

```lean
def exitSet (n : Ω → ℕ) (u : ℕ → Ω → ℝ) (L : ℝ) : Set Ω :=
  {ω | ∃ j ≤ n ω, L < |u j ω|}
```

### `PhyslibColdAtoms.Doppler.Recoil.exit_subset`

To cross the boundary the count must exceed the budget m.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.exit_subset.{u_1} {Ω : Type u_1} {L a U : ℝ} {n : Ω → ℕ}
  {u : ℕ → Ω → ℝ} {m : ℕ} (h0 : ∀ (ω : Ω), |u 0 ω| ≤ U)
  (hstep : ∀ (ω : Ω), ∀ j < n ω, |u (j + 1) ω - u j ω| ≤ a) (ha : 0 ≤ a) (hL : U + ↑m * a ≤ L) :
  PhyslibColdAtoms.Doppler.Recoil.exitSet n u L ⊆ {ω | m + 1 ≤ n ω}
```

Hypotheses:

- `h0 : ∀ (ω : Ω), |u 0 ω| ≤ U`
- `hstep : ∀ (ω : Ω), ∀ j < n ω, |u (j + 1) ω - u j ω| ≤ a`
- `ha : 0 ≤ a`
- `hL : U + ↑m * a ≤ L`

### `PhyslibColdAtoms.Doppler.Recoil.countTail`

Probability that the count has reached level n by time t.

```lean
def PhyslibColdAtoms.Doppler.Recoil.countTail.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  (P : MeasureTheory.Measure Ω) (N : ℝ → Ω → ℕ) (n : ℕ) (t : ℝ) : ℝ
```

Definition:

```lean
def countTail (P : Measure Ω) (N : ℝ → Ω → ℕ) (n : ℕ) (t : ℝ) : ℝ :=
  P.real {ω | n ≤ N t ω}
```

### `PhyslibColdAtoms.Doppler.Recoil.measurableSet_exitSet`

Measurable counts and post-jump shifts give a measurable excursion.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.measurableSet_exitSet.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {u : ℕ → Ω → ℝ} {n : Ω → ℕ} (hn : Measurable n) (hu : ∀ (j : ℕ), Measurable (u j)) (L : ℝ) :
  MeasurableSet (PhyslibColdAtoms.Doppler.Recoil.exitSet n u L)
```

Hypotheses:

- `hn : Measurable n`
- `hu : ∀ (j : ℕ), Measurable (u j)`

### `PhyslibColdAtoms.Doppler.Recoil.level_mass`

The mass of one count level is the gap between successive tails.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.level_mass.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} {N : ℝ → Ω → ℕ} [MeasureTheory.IsProbabilityMeasure P] {t : ℝ}
  (hm : Measurable (N t)) (k : ℕ) :
  P.real {ω | N t ω = k} =
    PhyslibColdAtoms.Doppler.Recoil.countTail P N k t -
      PhyslibColdAtoms.Doppler.Recoil.countTail P N (k + 1) t
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hm : Measurable (N t)`

### `PhyslibColdAtoms.Doppler.Recoil.flux_of_intensity`

Rate cap for a counting process whose crossing flux is the integral
of its instantaneous intensity on each count level. The intensity may
vary with time, velocity and unobserved internal state.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.flux_of_intensity.{u_1} {Ω : Type u_1} {T Λ : ℝ} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} {N : ℝ → Ω → ℕ} [MeasureTheory.IsProbabilityMeasure P]
  {r : ℝ → Ω → ℝ} (h0 : ∀ (ω : Ω), N 0 ω = 0) (hm : ∀ t ∈ Set.Ioo 0 T, Measurable (N t))
  (hc :
    ∀ (k : ℕ), ContinuousOn (PhyslibColdAtoms.Doppler.Recoil.countTail P N (k + 1)) (Set.Icc 0 T))
  (hi : ∀ t ∈ Set.Ioo 0 T, MeasureTheory.Integrable (r t) P)
  (hr : ∀ t ∈ Set.Ioo 0 T, ∀ᵐ (ω : Ω) ∂P, r t ω ≤ Λ)
  (hf :
    ∀ (k : ℕ),
      ∀ t ∈ Set.Ioo 0 T,
        HasDerivAt (PhyslibColdAtoms.Doppler.Recoil.countTail P N (k + 1))
          (∫ (ω : Ω) in {ω | N t ω = k}, r t ω ∂P) t) :
  PhyslibColdAtoms.Doppler.Recoil.BoundedFlux (PhyslibColdAtoms.Doppler.Recoil.countTail P N) Λ T
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h0 : ∀ (ω : Ω), N 0 ω = 0`
- `hm : ∀ t ∈ Set.Ioo 0 T, Measurable (N t)`
- `hc : ∀ (k : ℕ), ContinuousOn (PhyslibColdAtoms.Doppler.Recoil.countTail P N (k + 1)) (Set.Icc 0 T)`
- `hi : ∀ t ∈ Set.Ioo 0 T, MeasureTheory.Integrable (r t) P`
- `hr : ∀ t ∈ Set.Ioo 0 T, ∀ᵐ (ω : Ω) ∂P, r t ω ≤ Λ`
- `hf : ∀ (k : ℕ), ∀ t ∈ Set.Ioo 0 T, HasDerivAt (PhyslibColdAtoms.Doppler.Recoil.countTail P N (k + 1)) (∫ (ω : Ω) in {ω | N t ω = k}, r t ω ∂P) t`

### `PhyslibColdAtoms.Doppler.Recoil.exit_probability`

Probability of an excursion for a general shift budget and a
general rate cap. The Poisson law here is a bound on the actual law.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.exit_probability.{u_1} {Ω : Type u_1} {L a U T Λ : ℝ}
  [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {N : ℝ → Ω → ℕ} {u : ℕ → Ω → ℝ}
  [MeasureTheory.IsProbabilityMeasure P] {m : ℕ}
  (h :
    PhyslibColdAtoms.Doppler.Recoil.BoundedFlux (PhyslibColdAtoms.Doppler.Recoil.countTail P N) Λ T)
  (hΛ : 0 ≤ Λ) (hT : 0 ≤ T) (h0 : ∀ (ω : Ω), |u 0 ω| ≤ U)
  (hstep : ∀ (ω : Ω), ∀ j < N T ω, |u (j + 1) ω - u j ω| ≤ a) (ha : 0 ≤ a) (hL : U + ↑m * a ≤ L) :
  P.real (PhyslibColdAtoms.Doppler.Recoil.exitSet (N T) u L) ≤
    PhyslibColdAtoms.Doppler.Recoil.poissonTail (m + 1) (Λ * T)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h : PhyslibColdAtoms.Doppler.Recoil.BoundedFlux (PhyslibColdAtoms.Doppler.Recoil.countTail P N) Λ T`
- `hΛ : 0 ≤ Λ`
- `hT : 0 ≤ T`
- `h0 : ∀ (ω : Ω), |u 0 ω| ≤ U`
- `hstep : ∀ (ω : Ω), ∀ j < N T ω, |u (j + 1) ω - u j ω| ≤ a`
- `ha : 0 ≤ a`
- `hL : U + ↑m * a ≤ L`

### `PhyslibColdAtoms.Doppler.Recoil.benchmark_exit`

The first possible exit is after 76 kicks. Under the unit rate cap
its probability is less than 0.000372 over 50 lifetimes.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.benchmark_exit.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} {N : ℝ → Ω → ℕ} {u : ℕ → Ω → ℝ}
  [MeasureTheory.IsProbabilityMeasure P]
  (h :
    PhyslibColdAtoms.Doppler.Recoil.BoundedFlux (PhyslibColdAtoms.Doppler.Recoil.countTail P N) 1
      50)
  (h0 : ∀ (ω : Ω), u 0 ω = 0) (hstep : ∀ (ω : Ω), ∀ j < N 50 ω, |u (j + 1) ω - u j ω| ≤ 2 / 4500) :
  P.real (PhyslibColdAtoms.Doppler.Recoil.exitSet (N 50) u (1 / 30)) < 372 / 1000000
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h : PhyslibColdAtoms.Doppler.Recoil.BoundedFlux (PhyslibColdAtoms.Doppler.Recoil.countTail P N) 1 50`
- `h0 : ∀ (ω : Ω), u 0 ω = 0`
- `hstep : ∀ (ω : Ω), ∀ j < N 50 ω, |u (j + 1) ω - u j ω| ≤ 2 / 4500`

### `PhyslibColdAtoms.Doppler.Recoil.benchmark_record_sharp`

An arbitrary event can be controlled by bounding its probability on
the paths that remain in range. No independence from recoil is required.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.benchmark_record_sharp.{u_1} {Ω : Type u_1} {b : ℝ}
  [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {N : ℝ → Ω → ℕ} {u : ℕ → Ω → ℝ}
  [MeasureTheory.IsProbabilityMeasure P] {A : Set Ω}
  (h :
    PhyslibColdAtoms.Doppler.Recoil.BoundedFlux (PhyslibColdAtoms.Doppler.Recoil.countTail P N) 1
      50)
  (h0 : ∀ (ω : Ω), u 0 ω = 0) (hstep : ∀ (ω : Ω), ∀ j < N 50 ω, |u (j + 1) ω - u j ω| ≤ 2 / 4500)
  (hgood : P.real (A \ PhyslibColdAtoms.Doppler.Recoil.exitSet (N 50) u (1 / 30)) ≤ b) :
  P.real A < b + 372 / 1000000
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h : PhyslibColdAtoms.Doppler.Recoil.BoundedFlux (PhyslibColdAtoms.Doppler.Recoil.countTail P N) 1 50`
- `h0 : ∀ (ω : Ω), u 0 ω = 0`
- `hstep : ∀ (ω : Ω), ∀ j < N 50 ω, |u (j + 1) ω - u j ω| ≤ 2 / 4500`
- `hgood : P.real (A \ PhyslibColdAtoms.Doppler.Recoil.exitSet (N 50) u (1 / 30)) ≤ b`

### `PhyslibColdAtoms.Doppler.Recoil.benchmark_record`

The same transfer with a rounded budget of three in a thousand.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.benchmark_record.{u_1} {Ω : Type u_1} {b : ℝ} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} {N : ℝ → Ω → ℕ} {u : ℕ → Ω → ℝ}
  [MeasureTheory.IsProbabilityMeasure P] {A : Set Ω}
  (h :
    PhyslibColdAtoms.Doppler.Recoil.BoundedFlux (PhyslibColdAtoms.Doppler.Recoil.countTail P N) 1
      50)
  (h0 : ∀ (ω : Ω), u 0 ω = 0) (hstep : ∀ (ω : Ω), ∀ j < N 50 ω, |u (j + 1) ω - u j ω| ≤ 2 / 4500)
  (hgood : P.real (A \ PhyslibColdAtoms.Doppler.Recoil.exitSet (N 50) u (1 / 30)) ≤ b) :
  P.real A < b + 3 / 1000
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h : PhyslibColdAtoms.Doppler.Recoil.BoundedFlux (PhyslibColdAtoms.Doppler.Recoil.countTail P N) 1 50`
- `h0 : ∀ (ω : Ω), u 0 ω = 0`
- `hstep : ∀ (ω : Ω), ∀ j < N 50 ω, |u (j + 1) ω - u j ω| ≤ 2 / 4500`
- `hgood : P.real (A \ PhyslibColdAtoms.Doppler.Recoil.exitSet (N 50) u (1 / 30)) ≤ b`

### `PhyslibColdAtoms.Doppler.Recoil.record_of_tail`

If all excess mass has been charged to level 76 or higher, add the
same allowance directly to the in-range estimate.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.record_of_tail {b : ℝ} {p : ℕ → ℝ → ℝ} {q : ℝ}
  (h : PhyslibColdAtoms.Doppler.Recoil.BoundedFlux p 1 50) (hgood : q ≤ b + p 76 50) :
  q < b + 372 / 1000000
```

Hypotheses:

- `h : PhyslibColdAtoms.Doppler.Recoil.BoundedFlux p 1 50`
- `hgood : q ≤ b + p 76 50`
