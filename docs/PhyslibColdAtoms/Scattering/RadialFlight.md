# One partial wave in time is fixed by its start

Module `PhyslibColdAtoms.Scattering.RadialFlight`, source [`PhyslibColdAtoms/Scattering/RadialFlight.lean`](../../../PhyslibColdAtoms/Scattering/RadialFlight.lean).

## Overview

A partial wave `u(t, r)` solves `i ∂u/∂t = c (-u'' + q u)` on average over the distance. Its integral over a
stretch of time has a slope in time, so it solves the equation with the change of `u` as a source, and
`NoFlow` shows that its number of atoms stays the same. If `u` is zero at one time, the integral from that
time on holds no atoms, and `u` is zero at all times. If `u` holds as few atoms as you like at some times, the
integrals over short stretches hold none either.

## Key results

* `integral_sq_eq_of_solves` : the number of atoms of a solution with a slope in time stays the same.
* `IsRadialFlight` : a partial wave in time.
* `IsRadialFlight.eq_zero_of_start` : **a partial wave that starts at zero stays zero**.
* `IsRadialFlight.lintegral_sq_le` : a partial wave never holds more atoms than over some stretch of time.
* `IsRadialFlight.eq_zero_of_small` : one that holds as few atoms as you like at some times is zero.

## Hypotheses

`q` is locally integrable beyond `κ` and bounded from below. The wave is continuous, vanishes at `κ` evenly
over any stretch of time, and holds a bounded number of atoms over any stretch of time.

## A. The space of square integrable functions of the time

## B. The number of atoms in one partial wave

### `PhyslibColdAtoms.Scattering.integrable_sq_prod`

The squares are integrable over the time and the distance together.

```lean
theorem PhyslibColdAtoms.Scattering.integrable_sq_prod {κ : ℝ} {V : ℝ → ℝ → ℂ} {s T M : ℝ}
  (cV : ContinuousOn (fun p => V p.1 p.2) (Set.univ ×ˢ Set.Ioi κ))
  (hV :
    ∀ t ∈ Set.Icc s T,
      MeasureTheory.IntegrableOn (fun r => ‖V t r‖ ^ 2) (Set.Ioi κ) MeasureTheory.volume ∧
        ∫ (r : ℝ) in Set.Ioi κ, ‖V t r‖ ^ 2 ≤ M) :
  MeasureTheory.Integrable (fun p => ‖V p.1 p.2‖ ^ 2)
    ((MeasureTheory.volume.restrict (Set.Icc s T)).prod (MeasureTheory.volume.restrict (Set.Ioi κ)))
```

Hypotheses:

- `cV : ContinuousOn (fun p => V p.1 p.2) (Set.univ ×ˢ Set.Ioi κ)`
- `hV : ∀ t ∈ Set.Icc s T, MeasureTheory.IntegrableOn (fun r => ‖V t r‖ ^ 2) (Set.Ioi κ) MeasureTheory.volume ∧ ∫ (r : ℝ) in Set.Ioi κ, ‖V t r‖ ^ 2 ≤ M`

### `PhyslibColdAtoms.Scattering.integral_sq_eq_of_solves`

**The number of atoms in one partial wave stays the same.** Here `V` solves
`-V'' + q V = (i/c) D` with the rate of change `D = ∂V/∂t`, on average over the distance.

```lean
theorem PhyslibColdAtoms.Scattering.integral_sq_eq_of_solves {κ : ℝ} {V D : ℝ → ℝ → ℂ} {s T c B M : ℝ}
  (hsT : s ≤ T) (hc : c ≠ 0) {q : ℝ → ℝ}
  (hq : MeasureTheory.LocallyIntegrableOn q (Set.Ioi κ) MeasureTheory.volume)
  (hB : ∀ (r : ℝ), κ < r → -B ≤ q r)
  (cV : ContinuousOn (fun p => V p.1 p.2) (Set.univ ×ˢ Set.Ioi κ))
  (cD : ContinuousOn (fun p => D p.1 p.2) (Set.univ ×ˢ Set.Ioi κ))
  (hVD : ∀ (r : ℝ), κ < r → ∀ (t : ℝ), HasDerivAt (fun t => V t r) (D t r) t)
  (h0 : ∀ (ε : ℝ), 0 < ε → ∀ᶠ (r : ℝ) in nhdsWithin κ (Set.Ioi κ), ∀ t ∈ Set.Icc s T, ‖V t r‖ ≤ ε)
  (hV2 :
    ∀ t ∈ Set.Icc s T,
      MeasureTheory.IntegrableOn (fun r => ‖V t r‖ ^ 2) (Set.Ioi κ) MeasureTheory.volume ∧
        ∫ (r : ℝ) in Set.Ioi κ, ‖V t r‖ ^ 2 ≤ M)
  (hD2 :
    ∀ t ∈ Set.Icc s T,
      MeasureTheory.IntegrableOn (fun r => ‖D t r‖ ^ 2) (Set.Ioi κ) MeasureTheory.volume ∧
        ∫ (r : ℝ) in Set.Ioi κ, ‖D t r‖ ^ 2 ≤ M)
  (he :
    ∀ t ∈ Set.Icc s T,
      ∀ (τ : ℝ → ℝ),
        PhyslibColdAtoms.Scattering.IsTest κ τ →
          ∫ (r : ℝ), deriv (deriv τ) r • V t r =
            ∫ (r : ℝ), τ r • (q r • V t r - c⁻¹ • (Complex.I * D t r))) :
  ∫ (r : ℝ) in Set.Ioi κ, ‖V T r‖ ^ 2 = ∫ (r : ℝ) in Set.Ioi κ, ‖V s r‖ ^ 2
```

Hypotheses:

- `hsT : s ≤ T`
- `hc : c ≠ 0`
- `hq : MeasureTheory.LocallyIntegrableOn q (Set.Ioi κ) MeasureTheory.volume`
- `hB : ∀ (r : ℝ), κ < r → -B ≤ q r`
- `cV : ContinuousOn (fun p => V p.1 p.2) (Set.univ ×ˢ Set.Ioi κ)`
- `cD : ContinuousOn (fun p => D p.1 p.2) (Set.univ ×ˢ Set.Ioi κ)`
- `hVD : ∀ (r : ℝ), κ < r → ∀ (t : ℝ), HasDerivAt (fun t => V t r) (D t r) t`
- `h0 : ∀ (ε : ℝ), 0 < ε → ∀ᶠ (r : ℝ) in nhdsWithin κ (Set.Ioi κ), ∀ t ∈ Set.Icc s T, ‖V t r‖ ≤ ε`
- `hV2 : ∀ t ∈ Set.Icc s T, MeasureTheory.IntegrableOn (fun r => ‖V t r‖ ^ 2) (Set.Ioi κ) MeasureTheory.volume ∧ ∫ (r : ℝ) in Set.Ioi κ, ‖V t r‖ ^ 2 ≤ M`
- `hD2 : ∀ t ∈ Set.Icc s T, MeasureTheory.IntegrableOn (fun r => ‖D t r‖ ^ 2) (Set.Ioi κ) MeasureTheory.volume ∧ ∫ (r : ℝ) in Set.Ioi κ, ‖D t r‖ ^ 2 ≤ M`
- `he : ∀ t ∈ Set.Icc s T, ∀ (τ : ℝ → ℝ), PhyslibColdAtoms.Scattering.IsTest κ τ → ∫ (r : ℝ), deriv (deriv τ) r • V t r = ∫ (r : ℝ), τ r • (q r • V t r - c⁻¹ • (Complex.I * D t r))`

## C. A partial wave in time

### `PhyslibColdAtoms.Scattering.IsRadialFlight`

**One partial wave in time.** Beyond `κ` it is continuous, it vanishes at `κ`, it holds a bounded
number of atoms over any stretch of time, and `i ∂u/∂t = c (-u'' + q u)` on average over the distance.

```lean
structure PhyslibColdAtoms.Scattering.IsRadialFlight (q : ℝ → ℝ) (κ c : ℝ) (u : ℝ → ℝ → ℂ) : Prop
```

Definition:

```lean
structure IsRadialFlight (q : ℝ → ℝ) (κ c : ℝ) (u : ℝ → ℝ → ℂ) : Prop where
  continuousOn : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (univ ×ˢ Ioi κ)
  core : ∀ s T ε, 0 < ε → ∀ᶠ r in 𝓝[>] κ, ∀ t ∈ Icc s T, ‖u t r‖ ≤ ε
  atoms : ∀ s T, ∃ M, ∀ t ∈ Icc s T, IntegrableOn (fun r => ‖u t r‖ ^ 2) (Ioi κ) ∧ ∫ r in Ioi κ, ‖u t r‖ ^ 2 ≤ M
  equation : ∀ τ, IsTest κ τ → ∀ t, HasDerivAt (fun t => ∫ r, τ r • u t r)
    (-(Complex.I * c) * ∫ r, (q r * τ r - deriv (deriv τ) r) • u t r) t
```

### `PhyslibColdAtoms.Scattering.lintegral_sq_le_of_tendsto`

A limit has at most the mean square of the functions that approach it.

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_sq_le_of_tendsto.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {g : ℕ → α → ℂ} {f : α → ℂ} {C : ENNReal}
  (hg : ∀ (n : ℕ), MeasureTheory.AEStronglyMeasurable (g n) μ)
  (hb : ∀ (n : ℕ), ∫⁻ (r : α), ‖g n r‖ₑ ^ 2 ∂μ ≤ C)
  (hl : ∀ᵐ (r : α) ∂μ, Filter.Tendsto (fun n => g n r) Filter.atTop (nhds (f r))) :
  ∫⁻ (r : α), ‖f r‖ₑ ^ 2 ∂μ ≤ C
```

Hypotheses:

- `hg : ∀ (n : ℕ), MeasureTheory.AEStronglyMeasurable (g n) μ`
- `hb : ∀ (n : ℕ), ∫⁻ (r : α), ‖g n r‖ₑ ^ 2 ∂μ ≤ C`
- `hl : ∀ᵐ (r : α) ∂μ, Filter.Tendsto (fun n => g n r) Filter.atTop (nhds (f r))`

### `PhyslibColdAtoms.Scattering.IsRadialFlight.continuous_time`

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialFlight.continuous_time {κ : ℝ} {q : ℝ → ℝ} {c : ℝ}
  {u : ℝ → ℝ → ℂ} (h : PhyslibColdAtoms.Scattering.IsRadialFlight q κ c u) {r : ℝ} (hr : κ < r) :
  Continuous fun t => u t r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialFlight q κ c u`
- `hr : κ < r`

### `PhyslibColdAtoms.Scattering.IsRadialFlight.continuousOn_place`

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialFlight.continuousOn_place {κ : ℝ} {q : ℝ → ℝ} {c : ℝ}
  {u : ℝ → ℝ → ℂ} (h : PhyslibColdAtoms.Scattering.IsRadialFlight q κ c u) (t : ℝ) :
  ContinuousOn (u t) (Set.Ioi κ)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialFlight q κ c u`

### `PhyslibColdAtoms.Scattering.IsRadialFlight.eq_zero_of_start`

**A partial wave that starts at zero stays zero.**

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialFlight.eq_zero_of_start {κ : ℝ} {q : ℝ → ℝ} {c B : ℝ}
  {u : ℝ → ℝ → ℂ} (h : PhyslibColdAtoms.Scattering.IsRadialFlight q κ c u) (hc : c ≠ 0)
  (hq : MeasureTheory.LocallyIntegrableOn q (Set.Ioi κ) MeasureTheory.volume)
  (hB : ∀ (r : ℝ), κ < r → -B ≤ q r) {a : ℝ} (h0 : ∀ (r : ℝ), κ < r → u a r = 0) (t : ℝ) {r : ℝ}
  (hr : κ < r) : u t r = 0
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialFlight q κ c u`
- `hc : c ≠ 0`
- `hq : MeasureTheory.LocallyIntegrableOn q (Set.Ioi κ) MeasureTheory.volume`
- `hB : ∀ (r : ℝ), κ < r → -B ≤ q r`
- `h0 : ∀ (r : ℝ), κ < r → u a r = 0`
- `hr : κ < r`

### `PhyslibColdAtoms.Scattering.IsRadialFlight.lintegral_sq_le`

**A partial wave never holds more atoms than it does over some stretch of time.**

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialFlight.lintegral_sq_le {κ : ℝ} {q : ℝ → ℝ} {c B : ℝ}
  {u : ℝ → ℝ → ℂ} (h : PhyslibColdAtoms.Scattering.IsRadialFlight q κ c u) (hc : c ≠ 0)
  (hq : MeasureTheory.LocallyIntegrableOn q (Set.Ioi κ) MeasureTheory.volume)
  (hB : ∀ (r : ℝ), κ < r → -B ≤ q r) {η : ℝ}
  (hs : ∃ s, ∀ t ∈ Set.Icc s (s + 1), ∫ (r : ℝ) in Set.Ioi κ, ‖u t r‖ ^ 2 ≤ η) (t : ℝ) :
  ∫⁻ (r : ℝ) in Set.Ioi κ, ‖u t r‖ₑ ^ 2 ≤ ENNReal.ofReal η
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialFlight q κ c u`
- `hc : c ≠ 0`
- `hq : MeasureTheory.LocallyIntegrableOn q (Set.Ioi κ) MeasureTheory.volume`
- `hB : ∀ (r : ℝ), κ < r → -B ≤ q r`
- `hs : ∃ s, ∀ t ∈ Set.Icc s (s + 1), ∫ (r : ℝ) in Set.Ioi κ, ‖u t r‖ ^ 2 ≤ η`

### `PhyslibColdAtoms.Scattering.IsRadialFlight.eq_zero_of_small`

**A partial wave that holds as few atoms as you like at some times is zero.**

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialFlight.eq_zero_of_small {κ : ℝ} {q : ℝ → ℝ} {c B : ℝ}
  {u : ℝ → ℝ → ℂ} (h : PhyslibColdAtoms.Scattering.IsRadialFlight q κ c u) (hc : c ≠ 0)
  (hq : MeasureTheory.LocallyIntegrableOn q (Set.Ioi κ) MeasureTheory.volume)
  (hB : ∀ (r : ℝ), κ < r → -B ≤ q r)
  (hs : ∀ (η : ℝ), 0 < η → ∃ s, ∀ t ∈ Set.Icc s (s + 1), ∫ (r : ℝ) in Set.Ioi κ, ‖u t r‖ ^ 2 ≤ η)
  (t : ℝ) {r : ℝ} (hr : κ < r) : u t r = 0
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsRadialFlight q κ c u`
- `hc : c ≠ 0`
- `hq : MeasureTheory.LocallyIntegrableOn q (Set.Ioi κ) MeasureTheory.volume`
- `hB : ∀ (r : ℝ), κ < r → -B ≤ q r`
- `hs : ∀ (η : ℝ), 0 < η → ∃ s, ∀ t ∈ Set.Icc s (s + 1), ∫ (r : ℝ) in Set.Ioi κ, ‖u t r‖ ^ 2 ≤ η`
- `hr : κ < r`
