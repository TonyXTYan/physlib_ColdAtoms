# After a long flight there are no atoms where no momentum points

Module `PhyslibColdAtoms.TimeOfFlight.Cones`, source [`PhyslibColdAtoms/TimeOfFlight/Cones.lean`](../../../PhyslibColdAtoms/TimeOfFlight/Cones.lean).

## Overview

A free wave whose spectrum vanishes in a cone of directions leaves this cone: the probability to find
the atom there tends to zero. The far field gives this for a smooth spectrum, and the conservation of
probability carries it over to any spectrum.

## Key results

* `integral_norm_sq_wave_spectrum` : the probability is `∫ |φ|²` at every time, for any spectrum.
* `tendsto_wave_cone` : **an empty direction stays empty**.

## Hypotheses

No interactions during the flight and no gravity. The spectrum is integrable and square integrable.

### `PhyslibColdAtoms.TimeOfFlight.integral_norm_sq_wave_spectrum`

The probability at any time from the spectrum alone.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.integral_norm_sq_wave_spectrum.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {ħ m : ℝ} {φ : V → ℂ} (h1 : MeasureTheory.Integrable φ MeasureTheory.volume)
  (h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume) (t : ℝ) :
  MeasureTheory.Integrable (fun x => ‖PhyslibColdAtoms.TimeOfFlight.wave ħ m 0 φ x t‖ ^ 2)
      MeasureTheory.volume ∧
    ∫ (x : V), ‖PhyslibColdAtoms.TimeOfFlight.wave ħ m 0 φ x t‖ ^ 2 = ∫ (w : V), ‖φ w‖ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h1 : MeasureTheory.Integrable φ MeasureTheory.volume`
- `h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.tendsto_wave_cone`

**An empty direction stays empty**: if no momentum of a free wave points into a cone, the
probability to find the atom there tends to zero.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.tendsto_wave_cone.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ħ m : ℝ}
  (hħ : 0 < ħ) (hm : 0 < m) {φ : V → ℂ} (h1 : MeasureTheory.Integrable φ MeasureTheory.volume)
  (h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume) {C : Set V} (hC : MeasurableSet C)
  (hcone : ∀ (x : V) (r : ℝ), 0 < r → (r • x ∈ C ↔ x ∈ C)) (h0 : ∀ w ∈ C, φ w = 0) :
  Filter.Tendsto (fun t => ∫ (x : V) in C, ‖PhyslibColdAtoms.TimeOfFlight.wave ħ m 0 φ x t‖ ^ 2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hħ : 0 < ħ`
- `hm : 0 < m`
- `h1 : MeasureTheory.Integrable φ MeasureTheory.volume`
- `h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
- `hC : MeasurableSet C`
- `hcone : ∀ (x : V) (r : ℝ), 0 < r → (r • x ∈ C ↔ x ∈ C)`
- `h0 : ∀ w ∈ C, φ w = 0`
