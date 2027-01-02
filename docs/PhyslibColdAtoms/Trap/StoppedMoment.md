# Mean squared photon count before a stopping level

Module `PhyslibColdAtoms.Trap.StoppedMoment`, source [`PhyslibColdAtoms/Trap/StoppedMoment.lean`](../../../PhyslibColdAtoms/Trap/StoppedMoment.lean).

## Overview

Suppose the kick size is bounded. To estimate the squared Doppler
shift, using the largest allowed number of kicks throughout the
observation can be wasteful. At time t the expected square of the
count stopped at m is at most Λt + (Λt)², where Λ bounds the rate
only up to the stopping level.

The proof writes the square as a sum of consecutive odd numbers.
This gives an exact finite sum of weighted crossing probabilities.
The flux bound gives a differential inequality first for the mean,
then for the second moment.

## Key results

* `JumpLaw.stopped_second` bounds the second moment of the stopped
  count by that of a Poisson count at the maximum rate.

## Hypotheses

Nondecreasing counts start at zero and obey the level-crossing law.
No bound on the intensity after the stopping level is needed.

### `PhyslibColdAtoms.Doppler.Recoil.stopped_integrable`

The square of a stopped count is a bounded random variable.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.stopped_integrable.{u_1} {t : ℝ} {Ω : Type u_1} [MeasurableSpace Ω]
  {P : MeasureTheory.Measure Ω} {N : ℝ → Ω → ℕ} [MeasureTheory.IsProbabilityMeasure P]
  (hm : Measurable (N t)) (m : ℕ) : MeasureTheory.Integrable (fun ω => ↑(min (N t ω) m) ^ 2) P
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `hm : Measurable (N t)`

### `PhyslibColdAtoms.Doppler.Recoil.JumpLaw.stopped_second`

With a rate cap below level m the second moment of the count
stopped at m is bounded by the Poisson second moment at rate Λ.

```lean
theorem PhyslibColdAtoms.Doppler.Recoil.JumpLaw.stopped_second.{u_1} {Λ T t : ℝ} {Ω : Type u_1}
  [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω} {N : ℝ → Ω → ℕ}
  [MeasureTheory.IsProbabilityMeasure P] {r : ℝ → Ω → ℝ}
  (h : PhyslibColdAtoms.Doppler.Recoil.JumpLaw P N r T) {m : ℕ} (hΛ : 0 ≤ Λ)
  (hr : ∀ s ∈ Set.Ioo 0 T, ∀ (ω : Ω), N s ω < m → r s ω ≤ Λ) (ht : t ∈ Set.Icc 0 T) :
  ∫ (ω : Ω), ↑(min (N t ω) m) ^ 2 ∂P ≤ Λ * t + (Λ * t) ^ 2
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure P]`
- `h : PhyslibColdAtoms.Doppler.Recoil.JumpLaw P N r T`
- `hΛ : 0 ≤ Λ`
- `hr : ∀ s ∈ Set.Ioo 0 T, ∀ (ω : Ω), N s ω < m → r s ω ≤ Λ`
- `ht : t ∈ Set.Icc 0 T`
