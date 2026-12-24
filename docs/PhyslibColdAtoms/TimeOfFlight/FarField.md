# A long flight shows the momentum distribution

Module `PhyslibColdAtoms.TimeOfFlight.FarField`, source [`PhyslibColdAtoms/TimeOfFlight/FarField.lean`](../../../PhyslibColdAtoms/TimeOfFlight/FarField.lean).

## Overview

An atom with wave number density `|𝓕 ψ₀(w)|²`, `w = p/h`, is found after a flight of time `t` near
`x = ½ t² g + L w`, where `L = ht/m` (`reach`) is how far a wave number of one goes. Up to a phase and
the magnification `L`, the wave at time `t` is **exactly** the Fourier transform of `ψ₀` times the
phase factor `chirp L y = e^{iπ|y|²/L}`. That factor is close to one when `L` is large compared with the square of the
size of the source, and this gives the error at a finite time.

## Key results

* `norm_sq_wave_eq` : `Lᵈ |Ψ(½ t² g + L w, t)|² = |𝓕(chirp L · ψ₀)(w)|²`, at every `t > 0`.
* `norm_fourier_chirp_sub_le` : at every `w` the amplitude is off by at most `(π/L) ∫ |y|² |ψ₀|`.
* `far_field_error` : **the picture against the momentum distribution**. The integral over all
  positions of `| |Ψ(x,t)|² - |𝓕 ψ₀((x - ½ t² g)/L)|²/Lᵈ |` is at most
  `(m/ħt) (∫ |ψ₀|²)^{1/2} (∫ |y|⁴ |ψ₀|²)^{1/2}`. `far_field_error_gas` is the same for a gas with `Nⱼ`
  atoms in each wave `ψⱼ`.
* `tendsto_far_field` : without the fourth moment the integral still tends to zero.
* `integral_norm_sq_wave` : the number of atoms is conserved.

`fourier_toLp_ae` and `integral_norm_sq_fourier` are Plancherel's theorem for a function that is
integrable and square integrable, in terms of the Fourier integral itself.

## Hypotheses

No interactions during the flight. `ψ₀` and `𝓕 ψ₀` are integrable, and `ψ₀` is square integrable.

## A. Plancherel's theorem for the Fourier integral

### `PhyslibColdAtoms.TimeOfFlight.continuous_fourier`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.continuous_fourier.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : V → ℂ}
  (h1 : MeasureTheory.Integrable f MeasureTheory.volume) : Continuous (FourierTransform.fourier f)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h1 : MeasureTheory.Integrable f MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.fourier_toLp_ae`

For a function that is integrable and square integrable, the Fourier transform on `L²` is the
Fourier integral.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.fourier_toLp_ae.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : V → ℂ}
  (h1 : MeasureTheory.Integrable f MeasureTheory.volume)
  (h2 : MeasureTheory.MemLp f 2 MeasureTheory.volume) :
  ↑↑(FourierTransform.fourier (MeasureTheory.MemLp.toLp f h2)) =ᵐ[MeasureTheory.volume]
    FourierTransform.fourier f
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h1 : MeasureTheory.Integrable f MeasureTheory.volume`
- `h2 : MeasureTheory.MemLp f 2 MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.memLp_fourier`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.memLp_fourier.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : V → ℂ}
  (h1 : MeasureTheory.Integrable f MeasureTheory.volume)
  (h2 : MeasureTheory.MemLp f 2 MeasureTheory.volume) :
  MeasureTheory.MemLp (FourierTransform.fourier f) 2 MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h1 : MeasureTheory.Integrable f MeasureTheory.volume`
- `h2 : MeasureTheory.MemLp f 2 MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.integral_norm_sq_Lp`

The norm of a square integrable function, as an integral.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.integral_norm_sq_Lp.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (F : ↥(MeasureTheory.Lp ℂ 2 MeasureTheory.volume)) : ∫ (x : V), ‖↑↑F x‖ ^ 2 = ‖F‖ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`

### `PhyslibColdAtoms.TimeOfFlight.integral_norm_sq_fourier`

**Plancherel**: `∫ |𝓕 f|² = ∫ |f|²`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.integral_norm_sq_fourier.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : V → ℂ}
  (h1 : MeasureTheory.Integrable f MeasureTheory.volume)
  (h2 : MeasureTheory.MemLp f 2 MeasureTheory.volume) :
  ∫ (w : V), ‖FourierTransform.fourier f w‖ ^ 2 = ∫ (x : V), ‖f x‖ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h1 : MeasureTheory.Integrable f MeasureTheory.volume`
- `h2 : MeasureTheory.MemLp f 2 MeasureTheory.volume`

## B. The wave after the flight is a Fourier transform

### `PhyslibColdAtoms.TimeOfFlight.reach`

The distance `ht/m` that a wave number of one goes in the time `t`.

```lean
def PhyslibColdAtoms.TimeOfFlight.reach (ħ m t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def reach (ħ m t : ℝ) : ℝ := 2 * π * ħ * t / m
```

### `PhyslibColdAtoms.TimeOfFlight.reach_pos`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.reach_pos {ħ m t : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) :
  0 < PhyslibColdAtoms.TimeOfFlight.reach ħ m t
```

Hypotheses:

- `hħ : 0 < ħ`
- `hm : 0 < m`
- `ht : 0 < t`

### `PhyslibColdAtoms.TimeOfFlight.chirp`

The phase factor `e^{iπ|y|²/L}`.

```lean
def PhyslibColdAtoms.TimeOfFlight.chirp.{u_1} {V : Type u_1} [NormedAddCommGroup V] (L : ℝ) (y : V) : ℂ
```

Definition:

```lean
noncomputable def chirp (L : ℝ) (y : V) : ℂ := cexp (I * (π * ‖y‖ ^ 2 / L : ℝ))
```

### `PhyslibColdAtoms.TimeOfFlight.norm_chirp`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.norm_chirp.{u_1} {V : Type u_1} [NormedAddCommGroup V] (L : ℝ)
  (y : V) : ‖PhyslibColdAtoms.TimeOfFlight.chirp L y‖ = 1
```

### `PhyslibColdAtoms.TimeOfFlight.continuous_chirp`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.continuous_chirp.{u_1} {V : Type u_1} [NormedAddCommGroup V] (L : ℝ) :
  Continuous (PhyslibColdAtoms.TimeOfFlight.chirp L)
```

### `PhyslibColdAtoms.TimeOfFlight.norm_chirp_sub_one_le`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.norm_chirp_sub_one_le.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  {L : ℝ} (hL : 0 < L) (y : V) :
  ‖PhyslibColdAtoms.TimeOfFlight.chirp L y - 1‖ ≤ Real.pi / L * ‖y‖ ^ 2
```

Hypotheses:

- `hL : 0 < L`

### `PhyslibColdAtoms.TimeOfFlight.integrable_chirp`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.integrable_chirp.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : V → ℂ}
  (h1 : MeasureTheory.Integrable f MeasureTheory.volume) (L : ℝ) :
  MeasureTheory.Integrable (fun y => PhyslibColdAtoms.TimeOfFlight.chirp L y * f y)
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h1 : MeasureTheory.Integrable f MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.memLp_chirp`

```lean
theorem PhyslibColdAtoms.TimeOfFlight.memLp_chirp.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : V → ℂ}
  (h2 : MeasureTheory.MemLp f 2 MeasureTheory.volume) (L : ℝ) :
  MeasureTheory.MemLp (fun y => PhyslibColdAtoms.TimeOfFlight.chirp L y * f y) 2
    MeasureTheory.volume
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `h2 : MeasureTheory.MemLp f 2 MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.norm_sq_wave_eq`

**The density after a flight is the momentum density of `chirp L · ψ₀`**, magnified by `L = ht/m`
and moved by `½ t² g`. This is exact at every `t > 0`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.norm_sq_wave_eq.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ħ m t : ℝ}
  (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) (g : V) {ψ₀ : V → ℂ}
  (h1 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume)
  (hF : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume) (w : V) :
  PhyslibColdAtoms.TimeOfFlight.reach ħ m t ^ Module.finrank ℝ V *
      ‖PhyslibColdAtoms.TimeOfFlight.wave ħ m g (FourierTransform.fourier ψ₀)
            ((t ^ 2 / 2) • g + PhyslibColdAtoms.TimeOfFlight.reach ħ m t • w) t‖ ^
        2 =
    ‖FourierTransform.fourier
          (fun y =>
            PhyslibColdAtoms.TimeOfFlight.chirp (PhyslibColdAtoms.TimeOfFlight.reach ħ m t) y *
              ψ₀ y)
          w‖ ^
      2
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hħ : 0 < ħ`
- `hm : 0 < m`
- `ht : 0 < t`
- `h1 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume`
- `hF : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume`

## C. The error at a finite time

### `PhyslibColdAtoms.TimeOfFlight.norm_fourier_chirp_sub_le`

**Amplitudes.** At every `w` the transform with the phase factor differs from the momentum
amplitude by at most `(π/L) ∫ |y|² |ψ₀|`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.norm_fourier_chirp_sub_le.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {L : ℝ}
  (hL : 0 < L) {ψ₀ : V → ℂ} (h1 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume)
  (hm2 : MeasureTheory.Integrable (fun y => ‖y‖ ^ 2 * ‖ψ₀ y‖) MeasureTheory.volume) (w : V) :
  ‖FourierTransform.fourier (fun y => PhyslibColdAtoms.TimeOfFlight.chirp L y * ψ₀ y) w -
        FourierTransform.fourier ψ₀ w‖ ≤
    Real.pi / L * ∫ (y : V), ‖y‖ ^ 2 * ‖ψ₀ y‖
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hL : 0 < L`
- `h1 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume`
- `hm2 : MeasureTheory.Integrable (fun y => ‖y‖ ^ 2 * ‖ψ₀ y‖) MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.farField`

The density that the momentum distribution alone would give after the time `t`.

```lean
def PhyslibColdAtoms.TimeOfFlight.farField.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ħ m : ℝ)
  (g : V) (ψ₀ : V → ℂ) (x : V) (t : ℝ) : ℝ
```

Definition:

```lean
noncomputable def farField (ħ m : ℝ) (g : V) (ψ₀ : V → ℂ) (x : V) (t : ℝ) : ℝ :=
  (reach ħ m t ^ Module.finrank ℝ V)⁻¹ * ‖𝓕 ψ₀ ((reach ħ m t)⁻¹ • (x - (t ^ 2 / 2) • g))‖ ^ 2
```

### `PhyslibColdAtoms.TimeOfFlight.integral_norm_sq_wave`

**The number of atoms is conserved**: `∫ |Ψ(x,t)|² dx = ∫ |ψ₀|²`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.integral_norm_sq_wave.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ħ m t : ℝ}
  (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) (g : V) {ψ₀ : V → ℂ}
  (h1 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume)
  (h2 : MeasureTheory.MemLp ψ₀ 2 MeasureTheory.volume)
  (hF : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume) :
  ∫ (x : V), ‖PhyslibColdAtoms.TimeOfFlight.wave ħ m g (FourierTransform.fourier ψ₀) x t‖ ^ 2 =
    ∫ (y : V), ‖ψ₀ y‖ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hħ : 0 < ħ`
- `hm : 0 < m`
- `ht : 0 < t`
- `h1 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume`
- `h2 : MeasureTheory.MemLp ψ₀ 2 MeasureTheory.volume`
- `hF : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.far_field_error_chirp`

The error in terms of how far the phase factor is from one over the source.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.far_field_error_chirp.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ħ m t : ℝ}
  (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) (g : V) {ψ₀ : V → ℂ}
  (h1 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume)
  (h2 : MeasureTheory.MemLp ψ₀ 2 MeasureTheory.volume)
  (hF : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume) :
  ∫ (x : V),
      |‖PhyslibColdAtoms.TimeOfFlight.wave ħ m g (FourierTransform.fourier ψ₀) x t‖ ^ 2 -
          PhyslibColdAtoms.TimeOfFlight.farField ħ m g ψ₀ x t| ≤
    2 *
        √(∫ (y : V),
            ‖(PhyslibColdAtoms.TimeOfFlight.chirp (PhyslibColdAtoms.TimeOfFlight.reach ħ m t) y -
                    1) *
                  ψ₀ y‖ ^
              2) *
      √(∫ (y : V), ‖ψ₀ y‖ ^ 2)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hħ : 0 < ħ`
- `hm : 0 < m`
- `ht : 0 < t`
- `h1 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume`
- `h2 : MeasureTheory.MemLp ψ₀ 2 MeasureTheory.volume`
- `hF : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.far_field_error`

**A long flight shows the momentum distribution.** Summed over all positions, the density at time
`t` differs from the magnified momentum density by at most
`(m/ħt) (∫ |ψ₀|²)^{1/2} (∫ |y|⁴ |ψ₀|²)^{1/2}`. For one atom in a source of size `s` that is of the
order of `m s²/ħt`.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.far_field_error.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ħ m t : ℝ}
  (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) (g : V) {ψ₀ : V → ℂ}
  (h1 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume)
  (h2 : MeasureTheory.MemLp ψ₀ 2 MeasureTheory.volume)
  (hF : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume)
  (h4 : MeasureTheory.Integrable (fun y => ‖y‖ ^ 4 * ‖ψ₀ y‖ ^ 2) MeasureTheory.volume) :
  ∫ (x : V),
      |‖PhyslibColdAtoms.TimeOfFlight.wave ħ m g (FourierTransform.fourier ψ₀) x t‖ ^ 2 -
          PhyslibColdAtoms.TimeOfFlight.farField ħ m g ψ₀ x t| ≤
    m / (ħ * t) * √(∫ (y : V), ‖ψ₀ y‖ ^ 2) * √(∫ (y : V), ‖y‖ ^ 4 * ‖ψ₀ y‖ ^ 2)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hħ : 0 < ħ`
- `hm : 0 < m`
- `ht : 0 < t`
- `h1 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume`
- `h2 : MeasureTheory.MemLp ψ₀ 2 MeasureTheory.volume`
- `hF : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume`
- `h4 : MeasureTheory.Integrable (fun y => ‖y‖ ^ 4 * ‖ψ₀ y‖ ^ 2) MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.far_field_error_gas`

The same for a gas: `N j` atoms in the wave `ψ j`, with no interactions. The errors add up.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.far_field_error_gas.{u_1, u_2} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ħ m t : ℝ}
  (hħ : 0 < ħ) (hm : 0 < m) (ht : 0 < t) (g : V) {J : Type u_2} (s : Finset J) {N : J → ℝ}
  (hN : ∀ (j : J), 0 ≤ N j) {ψ : J → V → ℂ}
  (h1 : ∀ (j : J), MeasureTheory.Integrable (ψ j) MeasureTheory.volume)
  (h2 : ∀ (j : J), MeasureTheory.MemLp (ψ j) 2 MeasureTheory.volume)
  (hF : ∀ (j : J), MeasureTheory.Integrable (FourierTransform.fourier (ψ j)) MeasureTheory.volume)
  (h4 : ∀ (j : J), MeasureTheory.Integrable (fun y => ‖y‖ ^ 4 * ‖ψ j y‖ ^ 2) MeasureTheory.volume) :
  ∫ (x : V),
      |∑ j ∈ s,
            N j *
              ‖PhyslibColdAtoms.TimeOfFlight.wave ħ m g (FourierTransform.fourier (ψ j)) x t‖ ^ 2 -
          ∑ j ∈ s, N j * PhyslibColdAtoms.TimeOfFlight.farField ħ m g (ψ j) x t| ≤
    m / (ħ * t) * ∑ j ∈ s, N j * (√(∫ (y : V), ‖ψ j y‖ ^ 2) * √(∫ (y : V), ‖y‖ ^ 4 * ‖ψ j y‖ ^ 2))
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hħ : 0 < ħ`
- `hm : 0 < m`
- `ht : 0 < t`
- `hN : ∀ (j : J), 0 ≤ N j`
- `h1 : ∀ (j : J), MeasureTheory.Integrable (ψ j) MeasureTheory.volume`
- `h2 : ∀ (j : J), MeasureTheory.MemLp (ψ j) 2 MeasureTheory.volume`
- `hF : ∀ (j : J), MeasureTheory.Integrable (FourierTransform.fourier (ψ j)) MeasureTheory.volume`
- `h4 : ∀ (j : J), MeasureTheory.Integrable (fun y => ‖y‖ ^ 4 * ‖ψ j y‖ ^ 2) MeasureTheory.volume`

### `PhyslibColdAtoms.TimeOfFlight.tendsto_far_field`

**The limit of long flights** needs no fourth moment: the difference, summed over all positions,
tends to zero.

```lean
theorem PhyslibColdAtoms.TimeOfFlight.tendsto_far_field.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {ħ m : ℝ}
  (hħ : 0 < ħ) (hm : 0 < m) (g : V) {ψ₀ : V → ℂ}
  (h1 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume)
  (h2 : MeasureTheory.MemLp ψ₀ 2 MeasureTheory.volume)
  (hF : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume) :
  Filter.Tendsto
    (fun t =>
      ∫ (x : V),
        |‖PhyslibColdAtoms.TimeOfFlight.wave ħ m g (FourierTransform.fourier ψ₀) x t‖ ^ 2 -
            PhyslibColdAtoms.TimeOfFlight.farField ħ m g ψ₀ x t|)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ V]`
- `[BorelSpace V]`
- `hħ : 0 < ħ`
- `hm : 0 < m`
- `h1 : MeasureTheory.Integrable ψ₀ MeasureTheory.volume`
- `h2 : MeasureTheory.MemLp ψ₀ 2 MeasureTheory.volume`
- `hF : MeasureTheory.Integrable (FourierTransform.fourier ψ₀) MeasureTheory.volume`
