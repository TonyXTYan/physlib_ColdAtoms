# The wave itself after a long flight

Module `PhyslibColdAtoms.TimeOfFlight.FarWave`, source [`PhyslibColdAtoms/TimeOfFlight/FarWave.lean`](../../../PhyslibColdAtoms/TimeOfFlight/FarWave.lean).

## Overview

`FarField` compares densities. Here is the same for the wave with its phase: after a long flight a free
wave with the spectrum `φ` is `(m/2πiħt)^{d/2} e^{iπ|x|²/L} φ(x/L)` with `L = ht/m`. So two free waves in
different descriptions can be compared at late times through their spectra.

## Key results

* `farWave` : the wave far away; `integral_norm_sq_farWave` : it holds the probability `∫ |φ|²`.
* `tendsto_farWave` : **the wave after a long flight**, `∫ |Ψ - Ψ_far|² → 0`, for any spectrum.

## Hypotheses

No interactions during the flight and no gravity. The spectrum is integrable and square integrable.

### `PhyslibColdAtoms.TimeOfFlight.spreadFactor`

The prefactor `(m/2πiħt)^{d/2}` of a wave that spreads.

```lean
def PhyslibColdAtoms.TimeOfFlight.spreadFactor.{u_2} (V : Type u_2) [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (ħ m t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def spreadFactor (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ħ m t : ℝ) : ℂ :=
  (m / (2 * π * I * ħ * t) : ℂ) ^ (Module.finrank ℝ V / 2 : ℂ)
```

### `PhyslibColdAtoms.TimeOfFlight.farWave`

**The wave far away**: `(m/2πiħt)^{d/2} e^{iπ|x|²/L} φ(x/L)` with `L = ht/m`.

```lean
def PhyslibColdAtoms.TimeOfFlight.farWave.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (ħ m : ℝ) (φ : V → ℂ) (x : V) (t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def farWave (ħ m : ℝ) (φ : V → ℂ) (x : V) (t : ℝ) : ℂ :=
  spreadFactor V ħ m t * (chirp (reach ħ m t) x * φ ((reach ħ m t)⁻¹ • x))
```

### `PhyslibColdAtoms.TimeOfFlight.norm_sq_spreadFactor`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.norm_sq_spreadFactor.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
  ‖PhyslibColdAtoms.TimeOfFlight.spreadFactor V ħ m t‖ ^ 2 =
    (PhyslibColdAtoms.TimeOfFlight.reach ħ m t ^ Module.finrank ℝ V)⁻¹
```

Hypotheses:

- `hħ : 0 < ħ`
- `hm : 0 < m`
- `ht : 0 < t`

### `PhyslibColdAtoms.TimeOfFlight.norm_sq_farWave`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.norm_sq_farWave.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) (φ : V → ℂ)
  (x : V) :
  ‖PhyslibColdAtoms.TimeOfFlight.farWave ħ m φ x t‖ ^ 2 =
    (PhyslibColdAtoms.TimeOfFlight.reach ħ m t ^ Module.finrank ℝ V)⁻¹ *
      ‖φ ((PhyslibColdAtoms.TimeOfFlight.reach ħ m t)⁻¹ • x)‖ ^ 2
```

Hypotheses:

- `hħ : 0 < ħ`
- `hm : 0 < m`
- `ht : 0 < t`

### `PhyslibColdAtoms.TimeOfFlight.setIntegral_norm_sq_farWave`

The probability of the wave far away in a cone is that of the momenta in the cone.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.setIntegral_norm_sq_farWave.{u_1} {V : Type u_1}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {ħ m : ℝ} (hħ : 0 < ħ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) (φ : V → ℂ) {C : Set V}
  (hC : MeasurableSet C) (hcone : ∀ (x : V) (r : ℝ), 0 < r → (r • x ∈ C ↔ x ∈ C)) :
  ∫ (x : V) in C, ‖PhyslibColdAtoms.TimeOfFlight.farWave ħ m φ x t‖ ^ 2 = ∫ (w : V) in C, ‖φ w‖ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hħ : 0 < ħ`
- `hm : 0 < m`
- `ht : 0 < t`
- `hC : MeasurableSet C`
- `hcone : ∀ (x : V) (r : ℝ), 0 < r → (r • x ∈ C ↔ x ∈ C)`

### `PhyslibColdAtoms.TimeOfFlight.integral_norm_sq_farWave`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.integral_norm_sq_farWave.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ħ m : ℝ}
  (hħ : 0 < ħ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) (φ : V → ℂ) :
  ∫ (x : V), ‖PhyslibColdAtoms.TimeOfFlight.farWave ħ m φ x t‖ ^ 2 = ∫ (w : V), ‖φ w‖ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hħ : 0 < ħ`
- `hm : 0 < m`
- `ht : 0 < t`

### `PhyslibColdAtoms.TimeOfFlight.memLp_comp_smul`

A square integrable function stays one when its argument is magnified.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.memLp_comp_smul.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : V → ℂ}
  (h2 : MeasureTheory.MemLp f 2 MeasureTheory.volume) {a : ℝ} (ha0 : a ≠ 0) :
  MeasureTheory.MemLp (fun x => f (a • x)) 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h2 : MeasureTheory.MemLp f 2 MeasureTheory.volume`
- `ha0 : a ≠ 0`

### `PhyslibColdAtoms.TimeOfFlight.memLp_farWave`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.memLp_farWave.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ħ m : ℝ}
  (hħ : 0 < ħ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) {φ : V → ℂ}
  (h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume) :
  MeasureTheory.MemLp (fun x => PhyslibColdAtoms.TimeOfFlight.farWave ħ m φ x t) 2
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hħ : 0 < ħ`
- `hm : 0 < m`
- `ht : 0 < t`
- `h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.wave_eq_farWave`

The wave at the time `t` is the far one of `𝓕(chirp L · ψ₀)`, exactly.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.wave_eq_farWave.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ħ m : ℝ}
  (hħ : 0 < ħ) (hm : 0 < m) {t : ℝ} (ht : 0 < t) {ψ₀ : V → ℂ}
  (h1 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume)
  (hF : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume) (x : V) :
  PhyslibColdAtoms.TimeOfFlight.wave ħ m 0 (FourierTransform.fourier ψ₀) x t =
    PhyslibColdAtoms.TimeOfFlight.farWave ħ m
      (FourierTransform.fourier fun y =>
        PhyslibColdAtoms.TimeOfFlight.chirp (PhyslibColdAtoms.TimeOfFlight.reach ħ m t) y * ψ₀ y)
      x t
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hħ : 0 < ħ`
- `hm : 0 < m`
- `ht : 0 < t`
- `h1 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume`
- `hF : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.integral_norm_sq_add_le`

The square of a sum in the mean.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.integral_norm_sq_add_le.{u_2} {α : Type u_2} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} {f g : α → ℂ} (hf : MeasureTheory.MemLp f 2 μ)
  (hg : MeasureTheory.MemLp g 2 μ) :
  ∫ (x : α), ‖f x + g x‖ ^ 2 ∂μ ≤ 2 * ∫ (x : α), ‖f x‖ ^ 2 ∂μ + 2 * ∫ (x : α), ‖g x‖ ^ 2 ∂μ
```

Hypotheses:

- `hf : MeasureTheory.MemLp f 2 μ`
- `hg : MeasureTheory.MemLp g 2 μ`

### `PhyslibColdAtoms.TimeOfFlight.tendsto_sq_add`

If two families of waves disappear in the mean square, so does their sum.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.tendsto_sq_add.{u_2, u_3} {α : Type u_2} {ι : Type u_3}
  [MeasurableSpace α] {μ : MeasureTheory.Measure α} {T : Filter ι} {f g : ι → α → ℂ}
  (hf : ∀ᶠ (t : ι) in T, MeasureTheory.MemLp (f t) 2 μ)
  (hg : ∀ᶠ (t : ι) in T, MeasureTheory.MemLp (g t) 2 μ)
  (h1 : Filter.Tendsto (fun t => ∫ (x : α), ‖f t x‖ ^ 2 ∂μ) T (nhds 0))
  (h2 : Filter.Tendsto (fun t => ∫ (x : α), ‖g t x‖ ^ 2 ∂μ) T (nhds 0)) :
  Filter.Tendsto (fun t => ∫ (x : α), ‖f t x + g t x‖ ^ 2 ∂μ) T (nhds 0)
```

Hypotheses:

- `hf : ∀ᶠ (t : ι) in T, MeasureTheory.MemLp (f t) 2 μ`
- `hg : ∀ᶠ (t : ι) in T, MeasureTheory.MemLp (g t) 2 μ`
- `h1 : Filter.Tendsto (fun t => ∫ (x : α), ‖f t x‖ ^ 2 ∂μ) T (nhds 0)`
- `h2 : Filter.Tendsto (fun t => ∫ (x : α), ‖g t x‖ ^ 2 ∂μ) T (nhds 0)`

### `PhyslibColdAtoms.TimeOfFlight.memLp_wave`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.memLp_wave.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ħ m : ℝ}
  {φ : V → ℂ} (h1 : MeasureTheory.Integrable φ MeasureTheory.volume)
  (h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume) (t : ℝ) :
  MeasureTheory.MemLp (fun x => PhyslibColdAtoms.TimeOfFlight.wave ħ m 0 φ x t) 2
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h1 : MeasureTheory.Integrable φ MeasureTheory.volume`
- `h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.tendsto_farWave`

**The wave after a long flight**, with its phase, for any spectrum: `∫ |Ψ - Ψ_far|² → 0`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.tendsto_farWave.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ħ m : ℝ}
  (hħ : 0 < ħ) (hm : 0 < m) {φ : V → ℂ} (h1 : MeasureTheory.Integrable φ MeasureTheory.volume)
  (h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : V),
        ‖PhyslibColdAtoms.TimeOfFlight.wave ħ m 0 φ x t -
              PhyslibColdAtoms.TimeOfFlight.farWave ħ m φ x t‖ ^
          2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hħ : 0 < ħ`
- `hm : 0 < m`
- `h1 : MeasureTheory.Integrable φ MeasureTheory.volume`
- `h2 : MeasureTheory.MemLp φ 2 MeasureTheory.volume`
