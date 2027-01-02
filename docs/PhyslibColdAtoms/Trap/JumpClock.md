# Stopping the recoil clock and bounding its mean

Module `PhyslibColdAtoms.Trap.JumpClock`, source [`PhyslibColdAtoms/Trap/JumpClock.lean`](../../../PhyslibColdAtoms/Trap/JumpClock.lean).

## Overview

Before the m-th photon the atom may stay within a narrow range of
speeds where the rate is well controlled. Stop the count at m to use
that local rate cap. A second use of the same stopping operation gives
the expected count in terms of the crossing probabilities. The proof
only differentiates finite sums of these probabilities.

## Key results

* `JumpLaw.stop` sets the rate to zero after the threshold is reached.
* `JumpLaw.before` bounds the probability of reaching a count using
  the rate cap only below that count.
* `JumpLaw.mean_bounds` bounds the mean number of completed cycles from
  integrated rates on the full ensemble and on low-count paths.

## Hypotheses

The probability space, nondecreasing paths and intensity are inputs.
The forward equation states that the flow into level k+1 is the
integral of the intensity on level k. It specifies count marginals,
without specifying a conditional law for the entire sequence of waits.

### `PhyslibColdAtoms.Doppler.Recoil.JumpLaw`

Forward equation for a counting process with a possibly fluctuating
scattering intensity r. Time and intensity must be in reciprocal units.

```lean
structure PhyslibColdAtoms.Doppler.Recoil.JumpLaw.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  (P : MeasureTheory.Measure Ω) (N : ℝ → Ω → ℕ) (r : ℝ → Ω → ℝ) (T : ℝ) : Prop
```

Definition:

```lean
structure JumpLaw (P : Measure Ω) (N : ℝ → Ω → ℕ) (r : ℝ → Ω → ℝ) (T : ℝ) : Prop where
  /-- No completed cycles initially. -/
  start : ∀ ω, N 0 ω = 0
  /-- The path records a cumulative count. -/
  increasing : ∀ ω, MonotoneOn (fun t => N t ω) (Icc 0 T)
  /-- The count can be observed at any time. -/
  measurable : ∀ t ∈ Icc 0 T, Measurable (N t)
  /-- The probability of having reached a positive count has no atom in time. -/
  continuous : ∀ k, ContinuousOn (countTail P N (k + 1)) (Icc 0 T)
  /-- Scattering rates are nonnegative. -/
  nonneg : ∀ t ∈ Ioo 0 T, ∀ ω, 0 ≤ r t ω
  /-- The ensemble has finite mean rate. -/
  integrable : ∀ t ∈ Ioo 0 T, Integrable (r t) P
  /-- Probability crosses each level at the total rate on that level. -/
  forward : ∀ k t, t ∈ Ioo 0 T → HasDerivAt (countTail P N (k + 1))
    (∫ ω in {ω | N t ω = k}, r t ω ∂P) t
```

### `PhyslibColdAtoms.Doppler.Recoil.JumpLaw.stop`

Stop at m. All previous rates and all crossing probabilities up
to m inclusive are unchanged.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.JumpLaw.stop.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} {N : ℝ → Ω → ℕ} {r : ℝ → Ω → ℝ} {T : ℝ}
  (h : PhyslibColdAtoms.Doppler.Recoil.JumpLaw P N r T) (m : ℕ) :
  PhyslibColdAtoms.Doppler.Recoil.JumpLaw P (fun s ω => min (N s ω) m)
    (fun s => {ω | N s ω < m}.indicator (r s)) T
```

Hypotheses:

- `h : PhyslibColdAtoms.Doppler.Recoil.JumpLaw P N r T`

### `PhyslibColdAtoms.Doppler.Recoil.JumpLaw.stop_flux`

The stopped clock satisfies the crossing inequality with any
nonnegative rate cap valid strictly below the stopping level.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.JumpLaw.stop_flux.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {N : ℝ → Ω → ℕ}
  {r : ℝ → Ω → ℝ} {Λ T : ℝ} (h : PhyslibColdAtoms.Doppler.Recoil.JumpLaw P N r T) {m : ℕ}
  (hΛ : 0 ≤ Λ) (hr : ∀ s ∈ Set.Ioo 0 T, ∀ (ω : Ω), N s ω < m → r s ω ≤ Λ) :
  PhyslibColdAtoms.Doppler.Recoil.BoundedFlux
    (PhyslibColdAtoms.Doppler.Recoil.countTail P fun s ω => min (N s ω) m) Λ T
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h : PhyslibColdAtoms.Doppler.Recoil.JumpLaw P N r T`
- `hΛ : 0 ≤ Λ`
- `hr : ∀ s ∈ Set.Ioo 0 T, ∀ (ω : Ω), N s ω < m → r s ω ≤ Λ`

### `PhyslibColdAtoms.Doppler.Recoil.JumpLaw.before`

A rate bound valid until the m-th jump suffices to bound the chance
of reaching m. Later jumps may be arbitrarily fast.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.JumpLaw.before.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {N : ℝ → Ω → ℕ}
  {r : ℝ → Ω → ℝ} {Λ T t : ℝ} (h : PhyslibColdAtoms.Doppler.Recoil.JumpLaw P N r T) {m : ℕ}
  (hΛ : 0 ≤ Λ) (hr : ∀ s ∈ Set.Ioo 0 T, ∀ (ω : Ω), N s ω < m → r s ω ≤ Λ) (ht : t ∈ Set.Icc 0 T) :
  PhyslibColdAtoms.Doppler.Recoil.countTail P N m t ≤
    PhyslibColdAtoms.Doppler.Recoil.poissonTail m (Λ * t)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h : PhyslibColdAtoms.Doppler.Recoil.JumpLaw P N r T`
- `hΛ : 0 ≤ Λ`
- `hr : ∀ s ∈ Set.Ioo 0 T, ∀ (ω : Ω), N s ω < m → r s ω ≤ Λ`
- `ht : t ∈ Set.Icc 0 T`

### `PhyslibColdAtoms.Doppler.Recoil.JumpLaw.mean_envelope`

A lower bound on the ensemble rate below level m and an upper
bound B′ across all paths give bounds on the expected count in terms
of the primitive B starting at zero. No interchange of an infinite
sum with a derivative is needed.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.JumpLaw.mean_envelope.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {N : ℝ → Ω → ℕ}
  {r : ℝ → Ω → ℝ} {T : ℝ} (h : PhyslibColdAtoms.Doppler.Recoil.JumpLaw P N r T) (hT : 0 ≤ T) {m : ℕ}
  {a : ℝ} {B : ℝ → ℝ} (ha : ∀ s ∈ Set.Ioo 0 T, a ≤ ∫ (ω : Ω) in {ω | N s ω < m}, r s ω ∂P)
  (hcB : ContinuousOn B (Set.Icc 0 T)) (hB : B 0 = 0)
  (hb : ∀ s ∈ Set.Ioo 0 T, ∃ b, HasDerivAt B b s ∧ ∫ (ω : Ω), r s ω ∂P ≤ b) :
  a * T ≤ ∫ (ω : Ω), ↑(N T ω) ∂P ∧ ∫ (ω : Ω), ↑(N T ω) ∂P ≤ B T
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h : PhyslibColdAtoms.Doppler.Recoil.JumpLaw P N r T`
- `hT : 0 ≤ T`
- `ha : ∀ s ∈ Set.Ioo 0 T, a ≤ ∫ (ω : Ω) in {ω | N s ω < m}, r s ω ∂P`
- `hcB : ContinuousOn B (Set.Icc 0 T)`
- `hB : B 0 = 0`
- `hb : ∀ s ∈ Set.Ioo 0 T, ∃ b, HasDerivAt B b s ∧ ∫ (ω : Ω), r s ω ∂P ≤ b`

### `PhyslibColdAtoms.Doppler.Recoil.JumpLaw.mean_bounds`

Constant upper and lower bounds on the ensemble rate give
corresponding linear bounds on the expected count.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.JumpLaw.mean_bounds.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {N : ℝ → Ω → ℕ}
  {r : ℝ → Ω → ℝ} {T : ℝ} (h : PhyslibColdAtoms.Doppler.Recoil.JumpLaw P N r T) (hT : 0 ≤ T) {m : ℕ}
  {a b : ℝ} (ha : ∀ s ∈ Set.Ioo 0 T, a ≤ ∫ (ω : Ω) in {ω | N s ω < m}, r s ω ∂P)
  (hb : ∀ s ∈ Set.Ioo 0 T, ∫ (ω : Ω), r s ω ∂P ≤ b) :
  a * T ≤ ∫ (ω : Ω), ↑(N T ω) ∂P ∧ ∫ (ω : Ω), ↑(N T ω) ∂P ≤ b * T
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h : PhyslibColdAtoms.Doppler.Recoil.JumpLaw P N r T`
- `hT : 0 ≤ T`
- `ha : ∀ s ∈ Set.Ioo 0 T, a ≤ ∫ (ω : Ω) in {ω | N s ω < m}, r s ω ∂P`
- `hb : ∀ s ∈ Set.Ioo 0 T, ∫ (ω : Ω), r s ω ∂P ≤ b`
