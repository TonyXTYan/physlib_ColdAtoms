# The solutions known point by point are part of the flow

Module `PhyslibColdAtoms.Scattering.FlightsInFlow`, source [`PhyslibColdAtoms/Scattering/FlightsInFlow.lean`](../../../PhyslibColdAtoms/Scattering/FlightsInFlow.lean).

## Overview

`IsFlight` describes a solution that is continuous beyond the core and vanishes there point by point. `MeanFlight` has
exactly one solution in the mean square for every start. This file shows that every solution of the first kind is one
of the second kind. Its mean over a stretch of time solves the equation with a source, and so does the inverse of the
energy, applied to that source. The partial waves of the difference solve `u'' = W u` with `W > 0` and vanish at the
core, so they are zero.

## Key results

* `LongTail.eq_zero_of_smallNearCore` : only zero solves the lifted equation without a source.
* `LongTail.IsFlight.isMeanFlight` : **every solution known point by point is one in the mean square**.
* `LongTail.IsFlight.ae_eq_meanFlight` : it is where the flow takes its start.
* `LongTail.isMeanFlight_flight` : **the colliding packets are part of the flow**, for every square-integrable
  amplitude, Gaussians among them.

## Hypotheses

The potential is bounded beyond the core. For the colliding packets, `|U| ≤ D/r⁶` from some distance on.

### `PhyslibColdAtoms.Scattering.LongTail.probe`

The test function `τ(r)/r P_l` about the axis `m`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.probe {L : PhyslibColdAtoms.Scattering.LongTail} {τ : ℝ → ℝ}
  (hτ : PhyslibColdAtoms.Scattering.IsTest L.core τ) (l : ℕ)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) : ↥(PhyslibColdAtoms.Scattering.testFunctions L.core)
```

Definition:

```lean
noncomputable def probe {τ : ℝ → ℝ} (hτ : IsTest L.core τ) (l : ℕ) (m : Direction) : testFunctions L.core :=
  realTest (hτ.inSpace L.core_nonneg l m)
```

### `PhyslibColdAtoms.Scattering.LongTail.filled`

A wave function, zero in the core.

```lean
def PhyslibColdAtoms.Scattering.LongTail.filled {L : PhyslibColdAtoms.Scattering.LongTail}
  (D : PhyslibColdAtoms.Scattering.Waves L.core) : PhyslibColdAtoms.Scattering.Space3 → ℂ
```

Definition:

```lean
noncomputable def filled (D : Waves L.core) : Space3 → ℂ := {x : Space3 | L.core < ‖x‖}.indicator D
```

### `PhyslibColdAtoms.Scattering.LongTail.measurable_filled`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.measurable_filled {L : PhyslibColdAtoms.Scattering.LongTail}
  (D : PhyslibColdAtoms.Scattering.Waves L.core) :
  Measurable (PhyslibColdAtoms.Scattering.LongTail.filled D)
```

### `PhyslibColdAtoms.Scattering.LongTail.memLp_filled`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.memLp_filled {L : PhyslibColdAtoms.Scattering.LongTail}
  (D : PhyslibColdAtoms.Scattering.Waves L.core) :
  MeasureTheory.MemLp (PhyslibColdAtoms.Scattering.LongTail.filled D) 2 MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.LongTail.integral_filled`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integral_filled {L : PhyslibColdAtoms.Scattering.LongTail}
  (D : PhyslibColdAtoms.Scattering.Waves L.core) {ζ : PhyslibColdAtoms.Scattering.Space3 → ℝ} :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3),
      ζ x • ↑↑D x ∂PhyslibColdAtoms.Scattering.beyondCore L.core =
    ∫ (x : PhyslibColdAtoms.Scattering.Space3),
      ζ x • PhyslibColdAtoms.Scattering.LongTail.filled D x
```

### `PhyslibColdAtoms.Scattering.LongTail.integrable_smul_filled`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integrable_smul_filled
  {L : PhyslibColdAtoms.Scattering.LongTail} (D : PhyslibColdAtoms.Scattering.Waves L.core)
  {ζ : PhyslibColdAtoms.Scattering.Space3 → ℝ} (hζ : MeasureTheory.MemLp ζ 2 MeasureTheory.volume) :
  MeasureTheory.Integrable (fun x => ζ x • PhyslibColdAtoms.Scattering.LongTail.filled D x)
    MeasureTheory.volume
```

Hypotheses:

- `hζ : MeasureTheory.MemLp ζ 2 MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.LongTail.inner_shape`

An average over a shape is an average of the partial wave.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.inner_shape {L : PhyslibColdAtoms.Scattering.LongTail}
  (D : PhyslibColdAtoms.Scattering.Waves L.core) {τ : ℝ → ℝ}
  (hτ : PhyslibColdAtoms.Scattering.IsTest L.core τ) (l : ℕ)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  inner ℂ (L.energyOn.ι (PhyslibColdAtoms.Scattering.LongTail.probe hτ l m)) D =
    ∫ (r : ℝ),
      τ r • PhyslibColdAtoms.Scattering.partOf l m (PhyslibColdAtoms.Scattering.LongTail.filled D) r
```

Hypotheses:

- `hτ : PhyslibColdAtoms.Scattering.IsTest L.core τ`

### `PhyslibColdAtoms.Scattering.LongTail.memLp_partOf`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.memLp_partOf {L : PhyslibColdAtoms.Scattering.LongTail}
  (D : PhyslibColdAtoms.Scattering.Waves L.core) (l : ℕ)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  MeasureTheory.MemLp
    (PhyslibColdAtoms.Scattering.partOf l m (PhyslibColdAtoms.Scattering.LongTail.filled D)) 2
    (MeasureTheory.volume.restrict (Set.Ioi 0))
```

### `PhyslibColdAtoms.Scattering.LongTail.partOf_equation`

The equation without a source, for one partial wave.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.partOf_equation {L : PhyslibColdAtoms.Scattering.LongTail}
  {D : PhyslibColdAtoms.Scattering.Waves L.core}
  (h0 : ∀ (z : ↥(PhyslibColdAtoms.Scattering.testFunctions L.core)), inner ℂ (L.energyOn.T z) D = 0)
  {τ : ℝ → ℝ} (hτ : PhyslibColdAtoms.Scattering.IsTest L.core τ) (l : ℕ)
  (m : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (r : ℝ),
      ((↑l * (↑l + 1) / r ^ 2 + L.lifted r) * τ r - deriv (deriv τ) r) •
        PhyslibColdAtoms.Scattering.partOf l m (PhyslibColdAtoms.Scattering.LongTail.filled D) r =
    0
```

Hypotheses:

- `h0 : ∀ (z : ↥(PhyslibColdAtoms.Scattering.testFunctions L.core)), inner ℂ (L.energyOn.T z) D = 0`
- `hτ : PhyslibColdAtoms.Scattering.IsTest L.core τ`

### `PhyslibColdAtoms.Scattering.LongTail.SmallNearCore`

A wave function whose partial waves are small near the core, on average.

```lean
def PhyslibColdAtoms.Scattering.LongTail.SmallNearCore {L : PhyslibColdAtoms.Scattering.LongTail}
  (D : PhyslibColdAtoms.Scattering.Waves L.core) : Prop
```

Definition:

```lean
def SmallNearCore (D : Waves L.core) : Prop := ∀ (l : ℕ) (m : Direction) (ε : ℝ), 0 < ε → ∃ δ, 0 < δ ∧
  ∀ (τ : ℝ → ℝ) (hτ : IsTest L.core τ), tsupport τ ⊆ Ioo L.core (L.core + δ) →
    ‖⟪L.energyOn.ι (probe hτ l m), D⟫_ℂ‖ ≤ ε * ∫ r, |τ r|
```

### `PhyslibColdAtoms.Scattering.LongTail.SmallNearCore.sub`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.SmallNearCore.sub {L : PhyslibColdAtoms.Scattering.LongTail}
  {D D' : PhyslibColdAtoms.Scattering.Waves L.core}
  (h : PhyslibColdAtoms.Scattering.LongTail.SmallNearCore D)
  (h' : PhyslibColdAtoms.Scattering.LongTail.SmallNearCore D') :
  PhyslibColdAtoms.Scattering.LongTail.SmallNearCore (D - D')
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.LongTail.SmallNearCore D`
- `h' : PhyslibColdAtoms.Scattering.LongTail.SmallNearCore D'`

### `PhyslibColdAtoms.Scattering.LongTail.norm_integral_test_le`

An average of something small is small.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_integral_test_le
  {L : PhyslibColdAtoms.Scattering.LongTail} {τ : ℝ → ℝ}
  (hτ : PhyslibColdAtoms.Scattering.IsTest L.core τ) {«δ» ε : ℝ}
  (hs : tsupport τ ⊆ Set.Ioo L.core (L.core + «δ»)) {v : ℝ → ℂ}
  (hv : ∀ r ∈ Set.Ioo L.core (L.core + «δ»), ‖v r‖ ≤ ε) :
  ‖∫ (r : ℝ), τ r • v r‖ ≤ ε * ∫ (r : ℝ), |τ r|
```

Hypotheses:

- `hτ : PhyslibColdAtoms.Scattering.IsTest L.core τ`
- `hs : tsupport τ ⊆ Set.Ioo L.core (L.core + «δ»)`
- `hv : ∀ r ∈ Set.Ioo L.core (L.core + «δ»), ‖v r‖ ≤ ε`

### `PhyslibColdAtoms.Scattering.LongTail.smallNearCore_of_vanishes`

A wave function that vanishes at the core in the mean is small near it.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.smallNearCore_of_vanishes
  {L : PhyslibColdAtoms.Scattering.LongTail} {D : PhyslibColdAtoms.Scattering.Waves L.core}
  (h : PhyslibColdAtoms.Scattering.VanishesAtCore D) :
  PhyslibColdAtoms.Scattering.LongTail.SmallNearCore D
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.VanishesAtCore D`

### `PhyslibColdAtoms.Scattering.LongTail.abs_le_of_averages`

A continuous function whose averages are small is small.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.abs_le_of_averages {κ «δ» ε : ℝ} {b : ℝ → ℝ}
  (hb : ContinuousOn b (Set.Ioi κ))
  (h :
    ∀ (τ : ℝ → ℝ),
      PhyslibColdAtoms.Scattering.IsTest κ τ →
        tsupport τ ⊆ Set.Ioo κ (κ + «δ») → |∫ (r : ℝ), τ r * b r| ≤ ε * ∫ (r : ℝ), |τ r|)
  {r : ℝ} (hr : r ∈ Set.Ioo κ (κ + «δ»)) : |b r| ≤ ε
```

Hypotheses:

- `hb : ContinuousOn b (Set.Ioi κ)`
- `h : ∀ (τ : ℝ → ℝ), PhyslibColdAtoms.Scattering.IsTest κ τ → tsupport τ ⊆ Set.Ioo κ (κ + «δ») → |∫ (r : ℝ), τ r * b r| ≤ ε * ∫ (r : ℝ), |τ r|`
- `hr : r ∈ Set.Ioo κ (κ + «δ»)`

### `PhyslibColdAtoms.Scattering.LongTail.eq_zero_of_smallNearCore`

**Only zero solves the equation without a source**, among the wave functions that are small near the core.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.eq_zero_of_smallNearCore
  {L : PhyslibColdAtoms.Scattering.LongTail} {D : PhyslibColdAtoms.Scattering.Waves L.core}
  (h0 : ∀ (z : ↥(PhyslibColdAtoms.Scattering.testFunctions L.core)), inner ℂ (L.energyOn.T z) D = 0)
  (hs : PhyslibColdAtoms.Scattering.LongTail.SmallNearCore D) : D = 0
```

Hypotheses:

- `h0 : ∀ (z : ↥(PhyslibColdAtoms.Scattering.testFunctions L.core)), inner ℂ (L.energyOn.T z) D = 0`
- `hs : PhyslibColdAtoms.Scattering.LongTail.SmallNearCore D`

## The solutions known so far

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.memLp`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.memLp {L : PhyslibColdAtoms.Scattering.LongTail}
  {c : ℝ} {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ) (t : ℝ) :
  MeasureTheory.MemLp (Ψ t) 2 (PhyslibColdAtoms.Scattering.beyondCore L.core)
```

Hypotheses:

- `h : L.IsFlight c Ψ`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.isMeanFlight`

**Every solution known point by point is one in the mean square.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.isMeanFlight
  {L : PhyslibColdAtoms.Scattering.LongTail} {c : ℝ}
  {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ) (hc : c ≠ 0) :
  L.IsMeanFlight c fun t => MeasureTheory.MemLp.toLp (Ψ t) ⋯
```

Hypotheses:

- `h : L.IsFlight c Ψ`
- `hc : c ≠ 0`

### `PhyslibColdAtoms.Scattering.LongTail.IsFlight.ae_eq_meanFlight`

**A solution is where the flow takes its start.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.IsFlight.ae_eq_meanFlight
  {L : PhyslibColdAtoms.Scattering.LongTail} {c : ℝ}
  {Ψ : ℝ → PhyslibColdAtoms.Scattering.Space3 → ℂ} (h : L.IsFlight c Ψ) (hc : c ≠ 0)
  {Φ : ℝ → PhyslibColdAtoms.Scattering.Waves L.core} (hΦ : L.IsMeanFlight c Φ)
  (h0 : ↑↑(Φ 0) =ᵐ[PhyslibColdAtoms.Scattering.beyondCore L.core] Ψ 0) (t : ℝ) :
  ↑↑(Φ t) =ᵐ[PhyslibColdAtoms.Scattering.beyondCore L.core] Ψ t
```

Hypotheses:

- `h : L.IsFlight c Ψ`
- `hc : c ≠ 0`
- `hΦ : L.IsMeanFlight c Φ`
- `h0 : ↑↑(Φ 0) =ᵐ[PhyslibColdAtoms.Scattering.beyondCore L.core] Ψ 0`

### `PhyslibColdAtoms.Scattering.LongTail.isMeanFlight_flight`

**The colliding packets are part of the flow**, for every square-integrable amplitude.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.isMeanFlight_flight {L : PhyslibColdAtoms.Scattering.LongTail}
  {c R D : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  (f : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  L.IsMeanFlight c fun t =>
    (MeasureTheory.LpToLpRestrictCLM PhyslibColdAtoms.Scattering.Space3 ℂ ℂ MeasureTheory.volume 2
        {x | L.core < ‖x‖})
      ((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) f)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
