# Feedback cooling of one oscillator with a noisy detector

Module `PhyslibColdAtoms.Measurement.ColdDamping`, source [`PhyslibColdAtoms/Measurement/ColdDamping.lean`](../../../PhyslibColdAtoms/Measurement/ColdDamping.lean).

## Overview

A mode with the frequency `ω₀` is watched, and a force proportional to its measured velocity damps
it: `x'' + 2Γx' + ω₀²x = f`, where the amplitude decays at the rate `Γ`. Two white noises drive it.

* The detector shows `x + ζ`, so the loop feeds `-2Γζ'` back into the motion.
* A random force, for example the back-action of the measurement or a warm bath, adds `F/M`.

The mean square of a stationary variable is the integral of its spectrum, `⟨x²⟩ = ∫ S_x(ω) dω/2π`.
For white noises with the two-sided spectral densities `S_ζ` and `S_F` this file does the integrals:

  `⟨x²⟩ = Γ S_ζ + S_F/(4Γω₀²M²)`.

Stronger damping removes more of the random force and paints more of the detector's noise onto the
mode. The best compromise costs `ω₀√(S_ζ S_F)`, and since a detector and its back-action obey
`S_ζ S_F ≥ ħ²/4`, the loop cannot take `M ω₀²⟨x²⟩` below `ħω₀/2`, the value of the ground state.

## Key results

* `integral_response`, `integral_sq_mul_response` : `∫ dω/((ω²-ω₀²)² + 4Γ²ω²) = π/(2Γω₀²)` and
  `∫ ω²dω/((ω²-ω₀²)² + 4Γ²ω²) = π/(2Γ)`, for weak, critical and strong damping alike.
* `variance_eq` : the formula above.
* `two_mul_sqrt_le_energy`, `ground_state_le` : the bound.
* `energy_at_best_gain` : it is reached.

## What is assumed

The stationary mean square is the integral over the spectrum, which is the definition `variance` here;
the noises are white and independent; the loop has no delay and no limit to its bandwidth. For such an
ideal loop `⟨x'²⟩` diverges, so the statements are about `⟨x²⟩` alone.

## References

* S. Mancini, D. Vitali, P. Tombesi, *Optomechanical cooling of a macroscopic oscillator by homodyne
  feedback*, Phys. Rev. Lett. 80, 688 (1998).
* M. Poggio, C. L. Degen, H. J. Mamin, D. Rugar, *Feedback cooling of a cantilever's fundamental mode
  below 5 mK*, Phys. Rev. Lett. 99, 017201 (2007).
* J.-M. Courty, A. Heidmann, M. Pinard, *Quantum limits of cold damping with optomechanical coupling*,
  Eur. Phys. J. D 17, 399 (2001).

### `PhyslibColdAtoms.ColdDamping.response`

`|ω₀² - ω² - 2iΓω|⁻²`: the response of the damped mode to a force of frequency `ω`.

```lean
def PhyslibColdAtoms.ColdDamping.response (Γ ω₀ ω : ℝ) : ℝ
```

Definition:

```lean
noncomputable def response (Γ ω₀ ω : ℝ) : ℝ := ((ω ^ 2 - ω₀ ^ 2) ^ 2 + 4 * Γ ^ 2 * ω ^ 2)⁻¹
```

### `PhyslibColdAtoms.ColdDamping.denominator_pos`

```lean
theorem PhyslibColdAtoms.ColdDamping.denominator_pos {Γ ω₀ : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀) (ω : ℝ) :
  0 < (ω ^ 2 - ω₀ ^ 2) ^ 2 + 4 * Γ ^ 2 * ω ^ 2
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`

### `PhyslibColdAtoms.ColdDamping.response_pos`

```lean
theorem PhyslibColdAtoms.ColdDamping.response_pos {Γ ω₀ : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀) (ω : ℝ) :
  0 < PhyslibColdAtoms.ColdDamping.response Γ ω₀ ω
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`

### `PhyslibColdAtoms.ColdDamping.continuous_response`

```lean
theorem PhyslibColdAtoms.ColdDamping.continuous_response {Γ ω₀ : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
  Continuous (PhyslibColdAtoms.ColdDamping.response Γ ω₀)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`

### `PhyslibColdAtoms.ColdDamping.hasDerivAt_arctan`

The antiderivative of `(ω² + ω₀²) response`.

```lean
theorem PhyslibColdAtoms.ColdDamping.hasDerivAt_arctan {Γ ω₀ ω : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀)
  (hω : 0 < ω) :
  HasDerivAt (fun ω => Real.arctan ((ω - ω₀ ^ 2 * ω⁻¹) / (2 * Γ)) / (2 * Γ))
    ((ω ^ 2 + ω₀ ^ 2) * PhyslibColdAtoms.ColdDamping.response Γ ω₀ ω) ω
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`
- `hω : 0 < ω`

### `PhyslibColdAtoms.ColdDamping.tendsto_arg_atTop`

```lean
theorem PhyslibColdAtoms.ColdDamping.tendsto_arg_atTop {Γ ω₀ : ℝ} (hΓ : 0 < Γ) :
  Filter.Tendsto (fun ω => (ω - ω₀ ^ 2 * ω⁻¹) / (2 * Γ)) Filter.atTop Filter.atTop
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibColdAtoms.ColdDamping.tendsto_arg_zero`

```lean
theorem PhyslibColdAtoms.ColdDamping.tendsto_arg_zero {Γ ω₀ : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
  Filter.Tendsto (fun ω => (ω - ω₀ ^ 2 * ω⁻¹) / (2 * Γ)) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`

### `PhyslibColdAtoms.ColdDamping.integrableOn_sum`

The part of the integral that has an elementary antiderivative.

```lean
theorem PhyslibColdAtoms.ColdDamping.integrableOn_sum {Γ ω₀ : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
  MeasureTheory.IntegrableOn
      (fun ω => (ω ^ 2 + ω₀ ^ 2) * PhyslibColdAtoms.ColdDamping.response Γ ω₀ ω) (Set.Ioi 0)
      MeasureTheory.volume ∧
    ∫ (ω : ℝ) in Set.Ioi 0, (ω ^ 2 + ω₀ ^ 2) * PhyslibColdAtoms.ColdDamping.response Γ ω₀ ω =
      Real.pi / (2 * Γ)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`

### `PhyslibColdAtoms.ColdDamping.integrableOn_response`

```lean
theorem PhyslibColdAtoms.ColdDamping.integrableOn_response {Γ ω₀ : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
  MeasureTheory.IntegrableOn (PhyslibColdAtoms.ColdDamping.response Γ ω₀) (Set.Ioi 0)
    MeasureTheory.volume
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`

### `PhyslibColdAtoms.ColdDamping.integrableOn_sq_mul_response`

```lean
theorem PhyslibColdAtoms.ColdDamping.integrableOn_sq_mul_response {Γ ω₀ : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
  MeasureTheory.IntegrableOn (fun ω => ω ^ 2 * PhyslibColdAtoms.ColdDamping.response Γ ω₀ ω)
    (Set.Ioi 0) MeasureTheory.volume
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`

### `PhyslibColdAtoms.ColdDamping.integral_swap`

The frequencies `ω` and `ω₀²/ω` exchange the two integrals.

```lean
theorem PhyslibColdAtoms.ColdDamping.integral_swap {Γ ω₀ : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
  ∫ (ω : ℝ) in Set.Ioi 0, ω₀ ^ 2 * PhyslibColdAtoms.ColdDamping.response Γ ω₀ ω =
    ∫ (ω : ℝ) in Set.Ioi 0, ω ^ 2 * PhyslibColdAtoms.ColdDamping.response Γ ω₀ ω
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`

### `PhyslibColdAtoms.ColdDamping.integral_Ioi`

```lean
theorem PhyslibColdAtoms.ColdDamping.integral_Ioi {Γ ω₀ : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
  ∫ (ω : ℝ) in Set.Ioi 0, ω ^ 2 * PhyslibColdAtoms.ColdDamping.response Γ ω₀ ω = Real.pi / (4 * Γ)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`

### `PhyslibColdAtoms.ColdDamping.integral_sq_mul_response`

**`∫ ω²dω/((ω² - ω₀²)² + 4Γ²ω²) = π/(2Γ)`**, whatever the frequency of the mode.

```lean
theorem PhyslibColdAtoms.ColdDamping.integral_sq_mul_response {Γ ω₀ : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
  ∫ (ω : ℝ), ω ^ 2 * PhyslibColdAtoms.ColdDamping.response Γ ω₀ ω = Real.pi / (2 * Γ)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`

### `PhyslibColdAtoms.ColdDamping.integral_response`

**`∫ dω/((ω² - ω₀²)² + 4Γ²ω²) = π/(2Γω₀²)`.**

```lean
theorem PhyslibColdAtoms.ColdDamping.integral_response {Γ ω₀ : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀) :
  ∫ (ω : ℝ), PhyslibColdAtoms.ColdDamping.response Γ ω₀ ω = Real.pi / (2 * Γ * ω₀ ^ 2)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`

### `PhyslibColdAtoms.ColdDamping.variance`

The measured velocity fed back: mean square of `x` for a spectral density `Sζ` of the detector's
noise and `SF` of the random force, with the mass `M`; `S_x(ω) = (4Γ²ω² Sζ + SF/M²) response`.

```lean
def PhyslibColdAtoms.ColdDamping.variance (M Γ ω₀ Sζ SF : ℝ) : ℝ
```

Definition:

```lean
noncomputable def variance (M Γ ω₀ Sζ SF : ℝ) : ℝ :=
  (∫ ω, (4 * Γ ^ 2 * ω ^ 2 * Sζ + SF / M ^ 2) * response Γ ω₀ ω) / (2 * π)
```

### `PhyslibColdAtoms.ColdDamping.variance_eq`

**Mean square of the mode: detector noise that the loop paints on, plus what is left of the
random force.**

```lean
theorem PhyslibColdAtoms.ColdDamping.variance_eq {Γ ω₀ : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀) (M Sζ SF : ℝ) :
  PhyslibColdAtoms.ColdDamping.variance M Γ ω₀ Sζ SF = Γ * Sζ + SF / (4 * Γ * ω₀ ^ 2 * M ^ 2)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`

### `PhyslibColdAtoms.ColdDamping.two_mul_sqrt_le_energy`

**No gain beats `ω₀√(Sζ SF)`.**

```lean
theorem PhyslibColdAtoms.ColdDamping.two_mul_sqrt_le_energy {Γ ω₀ M Sζ SF : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀)
  (hM : 0 < M) (hζ : 0 ≤ Sζ) (hF : 0 ≤ SF) :
  ω₀ * √(Sζ * SF) ≤ M * ω₀ ^ 2 * PhyslibColdAtoms.ColdDamping.variance M Γ ω₀ Sζ SF
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`
- `hM : 0 < M`
- `hζ : 0 ≤ Sζ`
- `hF : 0 ≤ SF`

### `PhyslibColdAtoms.ColdDamping.ground_state_le`

**The loop cannot cool below the ground state**: with `Sζ SF ≥ ħ²/4`, the least product that quantum
mechanics allows a detector and its back-action, `M ω₀²⟨x²⟩ ≥ ħω₀/2`.

```lean
theorem PhyslibColdAtoms.ColdDamping.ground_state_le {Γ ω₀ M Sζ SF ħ : ℝ} (hΓ : 0 < Γ) (h0 : 0 < ω₀)
  (hM : 0 < M) (hζ : 0 ≤ Sζ) (hF : 0 ≤ SF) (h : ħ ^ 2 / 4 ≤ Sζ * SF) :
  ħ * ω₀ / 2 ≤ M * ω₀ ^ 2 * PhyslibColdAtoms.ColdDamping.variance M Γ ω₀ Sζ SF
```

Hypotheses:

- `hΓ : 0 < Γ`
- `h0 : 0 < ω₀`
- `hM : 0 < M`
- `hζ : 0 ≤ Sζ`
- `hF : 0 ≤ SF`
- `h : ħ ^ 2 / 4 ≤ Sζ * SF`

### `PhyslibColdAtoms.ColdDamping.energy_at_best_gain`

The bound is reached at the damping rate `Γ = √(SF/Sζ)/(2Mω₀)`.

```lean
theorem PhyslibColdAtoms.ColdDamping.energy_at_best_gain {ω₀ M Sζ SF : ℝ} (h0 : 0 < ω₀) (hM : 0 < M)
  (hζ : 0 < Sζ) (hF : 0 < SF) :
  M * ω₀ ^ 2 * PhyslibColdAtoms.ColdDamping.variance M (√SF / √Sζ / (2 * M * ω₀)) ω₀ Sζ SF =
    ω₀ * √(Sζ * SF)
```

Hypotheses:

- `h0 : 0 < ω₀`
- `hM : 0 < M`
- `hζ : 0 < Sζ`
- `hF : 0 < SF`
