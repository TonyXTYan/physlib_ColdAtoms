# Small disturbances of a uniform condensate

Module `PhyslibColdAtoms.Condensate.Linearised`, source [`PhyslibColdAtoms/Condensate/Linearised.lean`](../../../PhyslibColdAtoms/Condensate/Linearised.lean).

## Overview

The uniform state `√n e^{-iμt/ħ}` with `μ = gn` solves the time-dependent Gross-Pitaevskii equation
without a trap. Disturb it, `ψ = e^{-iμt/ħ}(√n + sφ)`, and ask how badly `ψ` fails to be a solution.
The answer is exact: the failure is a polynomial of third degree in `s`, and its first-order part is
the linearised equation that `Bogoliubov.linearised_iff` starts from. That equation is therefore a
derivative and not an assumption.

## Key results

* `residual_disturbed` : the failure to solve the equation is
  `e^{-iμt/ħ}(s Lφ - s² g√n(2|φ|² + φ²) - s³ g|φ|²φ)`, with
  `Lφ = iħ∂ₜφ + (ħ²/2m)Δφ - gn(φ + φ*)`.
* `hasDerivAt_residual` : so its derivative at `s = 0` is `e^{-iμt/ħ} Lφ`.
* `wave_iff` : for a wave of wave number `k` in any direction, that derivative vanishes everywhere if
  and only if the amplitudes solve the Bogoliubov-de Gennes equations.
* `spectrum` : such a wave exists if and only if `(ħω)² = ε(ε + 2gn)`.
* `residual_wave_le` : it solves the full equation up to an error of order `s²`, uniformly in space
  and time.

## What is assumed

Only the time-dependent Gross-Pitaevskii equation. Not proved: that a true solution which starts near
such a wave stays near it.

### `PhyslibColdAtoms.Linearised.residual`

How far `ψ` is from solving the Gross-Pitaevskii equation without a trap,
`iħ∂ₜψ - (-(ħ²/2m)Δψ + g|ψ|²ψ)`.

```lean
def PhyslibColdAtoms.Linearised.residual {d : ℕ} (m g : ℝ)
  (ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) (t : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℂ
```

Definition:

```lean
noncomputable def residual (m g : ℝ) (ψ : ℝ → Pos d → ℂ) (t : ℝ) (x : Pos d) : ℂ :=
  I * ℏ * deriv (fun t => ψ t x) t - gpOperator m g 0 (ψ t) x
```

### `PhyslibColdAtoms.Linearised.phase`

The phase factor `e^{-iμt/ħ}`, `μ = gn`.

```lean
def PhyslibColdAtoms.Linearised.phase (G t : ℝ) : ℂ
```

Definition:

```lean
noncomputable def phase (G t : ℝ) : ℂ := Complex.exp (((-(G / ℏ * t) : ℝ) : ℂ) * I)
```

### `PhyslibColdAtoms.Linearised.disturbed`

The disturbed condensate `e^{-iμt/ħ}(√n + sφ)`.

```lean
def PhyslibColdAtoms.Linearised.disturbed {d : ℕ} (g n s : ℝ)
  (φ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) (t : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℂ
```

Definition:

```lean
noncomputable def disturbed (g n s : ℝ) (φ : ℝ → Pos d → ℂ) (t : ℝ) (x : Pos d) : ℂ :=
  phase (g * n) t * (√n + s * φ t x)
```

### `PhyslibColdAtoms.Linearised.linear`

`Lφ = iħ∂ₜφ + (ħ²/2m)Δφ - G(φ + φ*)`.

```lean
def PhyslibColdAtoms.Linearised.linear {d : ℕ} (m G : ℝ) (φ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (t : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℂ
```

Definition:

```lean
noncomputable def linear (m G : ℝ) (φ : ℝ → Pos d → ℂ) (t : ℝ) (x : Pos d) : ℂ :=
  I * ℏ * deriv (fun t => φ t x) t + (ℏ ^ 2 / (2 * m) : ℝ) * lap (φ t) x -
    G * (φ t x + conj (φ t x))
```

### `PhyslibColdAtoms.Linearised.norm_phase`

```lean
theorem PhyslibColdAtoms.Linearised.norm_phase (G t : ℝ) : ‖PhyslibColdAtoms.Linearised.phase G t‖ = 1
```

### `PhyslibColdAtoms.Linearised.hasDerivAt_phase`

```lean
theorem PhyslibColdAtoms.Linearised.hasDerivAt_phase (G t : ℝ) :
  HasDerivAt (PhyslibColdAtoms.Linearised.phase G)
    (PhyslibColdAtoms.Linearised.phase G t * (↑(-(G / ↑Constants.ℏ)) * Complex.I)) t
```

### `PhyslibColdAtoms.Linearised.lap_affine`

```lean
theorem PhyslibColdAtoms.Linearised.lap_affine {d : ℕ} {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hφ : ContDiff ℝ 2 φ) (c b s : ℂ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.GrossPitaevskii.lap (fun x => c * (b + s * φ x)) x =
    c * (s * PhyslibColdAtoms.GrossPitaevskii.lap φ x)
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`

### `PhyslibColdAtoms.Linearised.residual_disturbed`

**Expansion about the uniform condensate**, exact in the size `s` of the disturbance.

```lean
theorem PhyslibColdAtoms.Linearised.residual_disturbed {d : ℕ} {m g n : ℝ} (hn : 0 ≤ n)
  {φ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {t : ℝ} {x : PhyslibColdAtoms.ManyAtoms.Pos d}
  (ht : DifferentiableAt ℝ (fun t => φ t x) t) (hx : ContDiff ℝ 2 (φ t)) (s : ℝ) :
  PhyslibColdAtoms.Linearised.residual m g (PhyslibColdAtoms.Linearised.disturbed g n s φ) t x =
    PhyslibColdAtoms.Linearised.phase (g * n) t *
      (↑s * PhyslibColdAtoms.Linearised.linear m (g * n) φ t x -
          ↑s ^ 2 * (↑g * ↑√n * (2 * ↑(‖φ t x‖ ^ 2) + φ t x ^ 2)) -
        ↑s ^ 3 * (↑g * ↑(‖φ t x‖ ^ 2) * φ t x))
```

Hypotheses:

- `hn : 0 ≤ n`
- `ht : DifferentiableAt ℝ (fun t => φ t x) t`
- `hx : ContDiff ℝ 2 (φ t)`

### `PhyslibColdAtoms.Linearised.residual_uniform`

The uniform condensate solves the equation.

```lean
theorem PhyslibColdAtoms.Linearised.residual_uniform {d : ℕ} {m g n : ℝ} (hn : 0 ≤ n) (t : ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.Linearised.residual m g
      (fun t x => PhyslibColdAtoms.Linearised.phase (g * n) t * ↑√n) t x =
    0
```

Hypotheses:

- `hn : 0 ≤ n`

### `PhyslibColdAtoms.Linearised.hasDerivAt_residual`

**The linearised equation is the derivative of the Gross-Pitaevskii equation** at the uniform
condensate, in the direction `φ`.

```lean
theorem PhyslibColdAtoms.Linearised.hasDerivAt_residual {d : ℕ} {m g n : ℝ} (hn : 0 ≤ n)
  {φ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {t : ℝ} {x : PhyslibColdAtoms.ManyAtoms.Pos d}
  (ht : DifferentiableAt ℝ (fun t => φ t x) t) (hx : ContDiff ℝ 2 (φ t)) :
  HasDerivAt
    (fun s =>
      PhyslibColdAtoms.Linearised.residual m g (PhyslibColdAtoms.Linearised.disturbed g n s φ) t x)
    (PhyslibColdAtoms.Linearised.phase (g * n) t *
      PhyslibColdAtoms.Linearised.linear m (g * n) φ t x)
    0
```

Hypotheses:

- `hn : 0 ≤ n`
- `ht : DifferentiableAt ℝ (fun t => φ t x) t`
- `hx : ContDiff ℝ 2 (φ t)`

## Waves

### `PhyslibColdAtoms.Linearised.wave`

The wave `u e^{i(ky-ωt)} + v e^{-i(ky-ωt)}`, `y = e·x`, travelling along the unit vector `e`.

```lean
def PhyslibColdAtoms.Linearised.wave {d : ℕ} (u v k ω : ℝ) (e : PhyslibColdAtoms.ManyAtoms.Pos d)
  (t : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) : ℂ
```

Definition:

```lean
noncomputable def wave (u v k ω : ℝ) (e : Pos d) (t : ℝ) (x : Pos d) : ℂ :=
  Bogoliubov.ripple u v k ω t (∑ a, e a * x a)
```

### `PhyslibColdAtoms.Linearised.contDiff_ripple`

```lean
theorem PhyslibColdAtoms.Linearised.contDiff_ripple (u v k ω t : ℝ) :
  ContDiff ℝ 2 (PhyslibColdAtoms.Bogoliubov.ripple u v k ω t)
```

### `PhyslibColdAtoms.Linearised.lap_plane`

`Δ` of a function of `e·x` is its second derivative, for a unit vector `e`.

```lean
theorem PhyslibColdAtoms.Linearised.lap_plane {d : ℕ} {F : ℝ → ℂ} (hF : ContDiff ℝ 2 F)
  {e : PhyslibColdAtoms.ManyAtoms.Pos d} (he : ∑ a, e a ^ 2 = 1)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.GrossPitaevskii.lap (fun x => F (∑ a, e a * x a)) x =
    deriv (deriv F) (∑ a, e a * x a)
```

Hypotheses:

- `hF : ContDiff ℝ 2 F`
- `he : ∑ a, e a ^ 2 = 1`

### `PhyslibColdAtoms.Linearised.linear_wave`

```lean
theorem PhyslibColdAtoms.Linearised.linear_wave {d : ℕ} {m u v k ω : ℝ}
  {e : PhyslibColdAtoms.ManyAtoms.Pos d} (he : ∑ a, e a ^ 2 = 1) (G t : ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.Linearised.linear m G (PhyslibColdAtoms.Linearised.wave u v k ω e) t x =
    Complex.I * ↑↑Constants.ℏ *
        deriv (fun t => PhyslibColdAtoms.Bogoliubov.ripple u v k ω t (∑ a, e a * x a)) t -
      (-↑(↑Constants.ℏ ^ 2 / (2 * m)) *
          deriv (deriv fun y => PhyslibColdAtoms.Bogoliubov.ripple u v k ω t y) (∑ a, e a * x a) +
        ↑G *
          (PhyslibColdAtoms.Bogoliubov.ripple u v k ω t (∑ a, e a * x a) +
            (starRingEnd ℂ) (PhyslibColdAtoms.Bogoliubov.ripple u v k ω t (∑ a, e a * x a))))
```

Hypotheses:

- `he : ∑ a, e a ^ 2 = 1`

### `PhyslibColdAtoms.Linearised.differentiable_wave_time`

```lean
theorem PhyslibColdAtoms.Linearised.differentiable_wave_time {d : ℕ} {u v k ω : ℝ}
  {e : PhyslibColdAtoms.ManyAtoms.Pos d} (t : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  DifferentiableAt ℝ (fun t => PhyslibColdAtoms.Linearised.wave u v k ω e t x) t
```

### `PhyslibColdAtoms.Linearised.contDiff_wave`

```lean
theorem PhyslibColdAtoms.Linearised.contDiff_wave {d : ℕ} {u v k ω : ℝ}
  {e : PhyslibColdAtoms.ManyAtoms.Pos d} (t : ℝ) :
  ContDiff ℝ 2 (PhyslibColdAtoms.Linearised.wave u v k ω e t)
```

### `PhyslibColdAtoms.Linearised.wave_iff`

**Bogoliubov-de Gennes equations from the Gross-Pitaevskii equation.** A small wave on a uniform
condensate solves the equation to first order, everywhere and at all times, if and only if
`(ε + gn)u + gn v = ħω u` and `gn u + (ε + gn)v = -ħω v`.

```lean
theorem PhyslibColdAtoms.Linearised.wave_iff {d : ℕ} {m g n u v k ω : ℝ}
  {e : PhyslibColdAtoms.ManyAtoms.Pos d} (hn : 0 ≤ n) (hk : k ≠ 0) (he : ∑ a, e a ^ 2 = 1) :
  (∀ (t : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      HasDerivAt
        (fun s =>
          PhyslibColdAtoms.Linearised.residual m g
            (PhyslibColdAtoms.Linearised.disturbed g n s
              (PhyslibColdAtoms.Linearised.wave u v k ω e))
            t x)
        0 0) ↔
    (PhyslibColdAtoms.Bogoliubov.kinetic m k + g * n) * u + g * n * v = ↑Constants.ℏ * ω * u ∧
      g * n * u + (PhyslibColdAtoms.Bogoliubov.kinetic m k + g * n) * v = -(↑Constants.ℏ * ω * v)
```

Hypotheses:

- `hn : 0 ≤ n`
- `hk : k ≠ 0`
- `he : ∑ a, e a ^ 2 = 1`

### `PhyslibColdAtoms.Linearised.spectrum`

**The Bogoliubov spectrum, from the Gross-Pitaevskii equation**: a wave with wave number `k` and
frequency `ω` can travel on the condensate, to first order in its size, if and only if
`(ħω)² = ε(ε + 2gn)`.

```lean
theorem PhyslibColdAtoms.Linearised.spectrum {d : ℕ} {m g n k ω : ℝ} {e : PhyslibColdAtoms.ManyAtoms.Pos d}
  (hn : 0 ≤ n) (hk : k ≠ 0) (he : ∑ a, e a ^ 2 = 1) :
  (∃ u v,
      (u ≠ 0 ∨ v ≠ 0) ∧
        ∀ (t : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d),
          HasDerivAt
            (fun s =>
              PhyslibColdAtoms.Linearised.residual m g
                (PhyslibColdAtoms.Linearised.disturbed g n s
                  (PhyslibColdAtoms.Linearised.wave u v k ω e))
                t x)
            0 0) ↔
    (↑Constants.ℏ * ω) ^ 2 =
      PhyslibColdAtoms.Bogoliubov.kinetic m k *
        (PhyslibColdAtoms.Bogoliubov.kinetic m k + 2 * (g * n))
```

Hypotheses:

- `hn : 0 ≤ n`
- `hk : k ≠ 0`
- `he : ∑ a, e a ^ 2 = 1`

### `PhyslibColdAtoms.Linearised.norm_wave_le`

```lean
theorem PhyslibColdAtoms.Linearised.norm_wave_le {d : ℕ} {u v k ω : ℝ}
  {e : PhyslibColdAtoms.ManyAtoms.Pos d} (t : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  ‖PhyslibColdAtoms.Linearised.wave u v k ω e t x‖ ≤ |u| + |v|
```

### `PhyslibColdAtoms.Linearised.residual_wave_le`

**How good the linearised solution is**: with amplitudes from the Bogoliubov-de Gennes equations,
the disturbed condensate solves the full Gross-Pitaevskii equation up to an error of second order in
`s`, the same bound at all places and times.

```lean
theorem PhyslibColdAtoms.Linearised.residual_wave_le {d : ℕ} {m g n u v k ω : ℝ}
  {e : PhyslibColdAtoms.ManyAtoms.Pos d} (hn : 0 ≤ n) (hk : k ≠ 0) (he : ∑ a, e a ^ 2 = 1)
  (h1 : (PhyslibColdAtoms.Bogoliubov.kinetic m k + g * n) * u + g * n * v = ↑Constants.ℏ * ω * u)
  (h2 : g * n * u + (PhyslibColdAtoms.Bogoliubov.kinetic m k + g * n) * v = -(↑Constants.ℏ * ω * v))
  (s t : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  ‖PhyslibColdAtoms.Linearised.residual m g
        (PhyslibColdAtoms.Linearised.disturbed g n s (PhyslibColdAtoms.Linearised.wave u v k ω e)) t
        x‖ ≤
    s ^ 2 * (|g| * (3 * √n * (|u| + |v|) ^ 2 + |s| * (|u| + |v|) ^ 3))
```

Hypotheses:

- `hn : 0 ≤ n`
- `hk : k ≠ 0`
- `he : ∑ a, e a ^ 2 = 1`
- `h1 : (PhyslibColdAtoms.Bogoliubov.kinetic m k + g * n) * u + g * n * v = ↑Constants.ℏ * ω * u`
- `h2 : g * n * u + (PhyslibColdAtoms.Bogoliubov.kinetic m k + g * n) * v = -(↑Constants.ℏ * ω * v)`
