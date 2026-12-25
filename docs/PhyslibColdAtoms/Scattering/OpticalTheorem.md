# The optical theorem and the balance on a sphere of momenta

Module `PhyslibColdAtoms.Scattering.OpticalTheorem`, source [`PhyslibColdAtoms/Scattering/OpticalTheorem.lean`](../../../PhyslibColdAtoms/Scattering/OpticalTheorem.lean).

## Overview

An elastic collision keeps the energy, so the atoms stay on a sphere of momenta `|K| = k`. An amplitude
`f(e → n) = Σ (2l+1) f_l P_l(n·e)` whose waves obey `Im f_l = k|f_l|²` keeps the number of atoms on it.

## Key results

* `integral_norm_sq_add_scatterOn` : the balance for any continuous symmetric amplitude `K` with
  `∫ K(e, n) conj K(e', n) dΩ(n) = (4π/k) Im K(e, e')`.
* `integral_waveSum_mul_conj` : a sum of partial waves has this property.
* `integral_norm_sq_waveSum` : **the optical theorem**, `∫ |f(e → n)|² dΩ(n) = (4π/k) Im f(e → e)`.
* `integral_norm_sq_add_scattered` : **no atoms are lost on the sphere**, for any continuous beam.

## Hypotheses

`Σ (2l+1)|f_l| < ∞` and `Im f_l = k|f_l|²`. `AtomsConserved` proves both for two atoms.

## A. Continuous kernels on the directions

### `PhyslibColdAtoms.Scattering.continuous_right`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_right
  {K : ↑PhyslibColdAtoms.Scattering.Direction → ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  (h : Continuous fun y => K y.1 y.2) (e : ↑PhyslibColdAtoms.Scattering.Direction) :
  Continuous (K e)
```

Hypotheses:

- `h : Continuous fun y => K y.1 y.2`

### `PhyslibColdAtoms.Scattering.continuous_swap`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_swap
  {K : ↑PhyslibColdAtoms.Scattering.Direction → ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  (h : Continuous fun y => K y.1 y.2) : Continuous fun y => K y.2 y.1
```

Hypotheses:

- `h : Continuous fun y => K y.1 y.2`

### `PhyslibColdAtoms.Scattering.integral_directions_swap`

The order of two integrals over the directions does not matter.

```lean
theorem PhyslibColdAtoms.Scattering.integral_directions_swap
  {F : ↑PhyslibColdAtoms.Scattering.Direction → ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  (h : Continuous fun y => F y.1 y.2) :
  ∫ (x : ↑PhyslibColdAtoms.Scattering.Direction),
      ∫ (y : ↑PhyslibColdAtoms.Scattering.Direction),
        F x y ∂PhyslibColdAtoms.Scattering.solidAngle ∂PhyslibColdAtoms.Scattering.solidAngle =
    ∫ (y : ↑PhyslibColdAtoms.Scattering.Direction),
      ∫ (x : ↑PhyslibColdAtoms.Scattering.Direction),
        F x y ∂PhyslibColdAtoms.Scattering.solidAngle ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `h : Continuous fun y => F y.1 y.2`

### `PhyslibColdAtoms.Scattering.continuous_integral_directions`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_integral_directions
  {F : ↑PhyslibColdAtoms.Scattering.Direction → ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  (h : Continuous fun y => F y.1 y.2) :
  Continuous fun x =>
    ∫ (y : ↑PhyslibColdAtoms.Scattering.Direction), F x y ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `h : Continuous fun y => F y.1 y.2`

### `PhyslibColdAtoms.Scattering.scatterOn`

The scattered atoms of a beam `g`: `∫ g(e) K(e, n) dΩ(e)`.

```lean
def PhyslibColdAtoms.Scattering.scatterOn
  (K : ↑PhyslibColdAtoms.Scattering.Direction → ↑PhyslibColdAtoms.Scattering.Direction → ℂ)
  (g : ↑PhyslibColdAtoms.Scattering.Direction → ℂ) (n : ↑PhyslibColdAtoms.Scattering.Direction) : ℂ
```

Definition:

```lean
noncomputable def scatterOn (K : Direction → Direction → ℂ) (g : Direction → ℂ) (n : Direction) : ℂ :=
  ∫ e, g e * K e n ∂solidAngle
```

### `PhyslibColdAtoms.Scattering.beamLoss`

What the beam loses.

```lean
def PhyslibColdAtoms.Scattering.beamLoss
  (K : ↑PhyslibColdAtoms.Scattering.Direction → ↑PhyslibColdAtoms.Scattering.Direction → ℂ)
  (g : ↑PhyslibColdAtoms.Scattering.Direction → ℂ) : ℂ
```

Definition:

```lean
noncomputable def beamLoss (K : Direction → Direction → ℂ) (g : Direction → ℂ) : ℂ :=
  ∫ n, conj (g n) * ∫ e, g e * ((K e n).im : ℝ) ∂solidAngle ∂solidAngle
```

### `PhyslibColdAtoms.Scattering.continuous_scatterOn`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_scatterOn
  {K : ↑PhyslibColdAtoms.Scattering.Direction → ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  {g : ↑PhyslibColdAtoms.Scattering.Direction → ℂ} (hK : Continuous fun y => K y.1 y.2)
  (hg : Continuous g) : Continuous (PhyslibColdAtoms.Scattering.scatterOn K g)
```

Hypotheses:

- `hK : Continuous fun y => K y.1 y.2`
- `hg : Continuous g`

### `PhyslibColdAtoms.Scattering.integral_scatterOn_mul_conj`

```lean
theorem PhyslibColdAtoms.Scattering.integral_scatterOn_mul_conj
  {K : ↑PhyslibColdAtoms.Scattering.Direction → ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  {g : ↑PhyslibColdAtoms.Scattering.Direction → ℂ} (hK : Continuous fun y => K y.1 y.2)
  (hg : Continuous g) {a : ℝ}
  (ho :
    ∀ (e e' : ↑PhyslibColdAtoms.Scattering.Direction),
      ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          K e n * (starRingEnd ℂ) (K e' n) ∂PhyslibColdAtoms.Scattering.solidAngle =
        ↑(a * (K e e').im)) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      PhyslibColdAtoms.Scattering.scatterOn K g n *
        (starRingEnd ℂ)
          (PhyslibColdAtoms.Scattering.scatterOn K g n) ∂PhyslibColdAtoms.Scattering.solidAngle =
    ↑a * PhyslibColdAtoms.Scattering.beamLoss K g
```

Hypotheses:

- `hK : Continuous fun y => K y.1 y.2`
- `hg : Continuous g`
- `ho : ∀ (e e' : ↑PhyslibColdAtoms.Scattering.Direction), ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction), K e n * (starRingEnd ℂ) (K e' n) ∂PhyslibColdAtoms.Scattering.solidAngle = ↑(a * (K e e').im)`

### `PhyslibColdAtoms.Scattering.integral_interference`

```lean
theorem PhyslibColdAtoms.Scattering.integral_interference
  {K : ↑PhyslibColdAtoms.Scattering.Direction → ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  {g : ↑PhyslibColdAtoms.Scattering.Direction → ℂ} (hK : Continuous fun y => K y.1 y.2)
  (hg : Continuous g) (hs : ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), K e n = K n e) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      (starRingEnd ℂ) (g n) * PhyslibColdAtoms.Scattering.scatterOn K g n -
        g n *
          (starRingEnd ℂ)
            (PhyslibColdAtoms.Scattering.scatterOn K g n) ∂PhyslibColdAtoms.Scattering.solidAngle =
    2 * Complex.I * PhyslibColdAtoms.Scattering.beamLoss K g
```

Hypotheses:

- `hK : Continuous fun y => K y.1 y.2`
- `hg : Continuous g`
- `hs : ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), K e n = K n e`

### `PhyslibColdAtoms.Scattering.integral_norm_sq_add_scatterOn`

**The balance on a sphere**: with the optical theorem between two beams, nothing is lost.

```lean
theorem PhyslibColdAtoms.Scattering.integral_norm_sq_add_scatterOn
  {K : ↑PhyslibColdAtoms.Scattering.Direction → ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  {g : ↑PhyslibColdAtoms.Scattering.Direction → ℂ} (hK : Continuous fun y => K y.1 y.2)
  (hg : Continuous g) (hs : ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), K e n = K n e) {k : ℝ}
  (hk : 0 < k)
  (ho :
    ∀ (e e' : ↑PhyslibColdAtoms.Scattering.Direction),
      ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          K e n * (starRingEnd ℂ) (K e' n) ∂PhyslibColdAtoms.Scattering.solidAngle =
        ↑(4 * Real.pi / k * (K e e').im)) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ‖g n + Complex.I * ↑k / (2 * ↑Real.pi) * PhyslibColdAtoms.Scattering.scatterOn K g n‖ ^
        2 ∂PhyslibColdAtoms.Scattering.solidAngle =
    ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ‖g n‖ ^ 2 ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hK : Continuous fun y => K y.1 y.2`
- `hg : Continuous g`
- `hs : ∀ (e n : ↑PhyslibColdAtoms.Scattering.Direction), K e n = K n e`
- `hk : 0 < k`
- `ho : ∀ (e e' : ↑PhyslibColdAtoms.Scattering.Direction), ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction), K e n * (starRingEnd ℂ) (K e' n) ∂PhyslibColdAtoms.Scattering.solidAngle = ↑(4 * Real.pi / k * (K e e').im)`

## B. An amplitude made of partial waves

### `PhyslibColdAtoms.Scattering.waveSum`

`Σ (2l+1) f_l P_l(n·e)`.

```lean
def PhyslibColdAtoms.Scattering.waveSum (f : ℕ → ℂ) (e n : ↑PhyslibColdAtoms.Scattering.Direction) : ℂ
```

Definition:

```lean
noncomputable def waveSum (f : ℕ → ℂ) (e n : Direction) : ℂ :=
  ∑' l, (2 * l + 1) * f l * (legendre l (inner ℝ (n : Space3) (e : Space3)) : ℝ)
```

### `PhyslibColdAtoms.Scattering.norm_sumTerm_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_sumTerm_le (f : ℕ → ℂ) (l : ℕ)
  (e n : ↑PhyslibColdAtoms.Scattering.Direction) :
  ‖(2 * ↑l + 1) * f l * ↑(PhyslibColdAtoms.Scattering.legendre l (inner ℝ ↑n ↑e))‖ ≤
    (2 * ↑l + 1) * ‖f l‖
```

### `PhyslibColdAtoms.Scattering.continuous_sumTerm`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_sumTerm (f : ℕ → ℂ) (l : ℕ) :
  Continuous fun y =>
    (2 * ↑l + 1) * f l * ↑(PhyslibColdAtoms.Scattering.legendre l (inner ℝ ↑y.2 ↑y.1))
```

### `PhyslibColdAtoms.Scattering.waveSum_symm`

```lean
theorem PhyslibColdAtoms.Scattering.waveSum_symm (f : ℕ → ℂ)
  (e n : ↑PhyslibColdAtoms.Scattering.Direction) :
  PhyslibColdAtoms.Scattering.waveSum f e n = PhyslibColdAtoms.Scattering.waveSum f n e
```

### `PhyslibColdAtoms.Scattering.summable_sumTerm`

```lean
theorem PhyslibColdAtoms.Scattering.summable_sumTerm {f : ℕ → ℂ}
  (hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖) (e n : ↑PhyslibColdAtoms.Scattering.Direction) :
  Summable fun l => (2 * ↑l + 1) * f l * ↑(PhyslibColdAtoms.Scattering.legendre l (inner ℝ ↑n ↑e))
```

Hypotheses:

- `hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖`

### `PhyslibColdAtoms.Scattering.continuous_waveSum`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_waveSum {f : ℕ → ℂ}
  (hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖) :
  Continuous fun y => PhyslibColdAtoms.Scattering.waveSum f y.1 y.2
```

Hypotheses:

- `hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖`

### `PhyslibColdAtoms.Scattering.continuous_waveSum_right`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_waveSum_right {f : ℕ → ℂ}
  (hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖) (e : ↑PhyslibColdAtoms.Scattering.Direction) :
  Continuous (PhyslibColdAtoms.Scattering.waveSum f e)
```

Hypotheses:

- `hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖`

### `PhyslibColdAtoms.Scattering.hasSum_integral_waveSum`

A continuous weight goes through the sum over the waves.

```lean
theorem PhyslibColdAtoms.Scattering.hasSum_integral_waveSum {f : ℕ → ℂ}
  (hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖) {g : ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  (hg : Continuous g) (e : ↑PhyslibColdAtoms.Scattering.Direction) :
  HasSum
    (fun l =>
      (2 * ↑l + 1) * f l *
        ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
          ↑(PhyslibColdAtoms.Scattering.legendre l (inner ℝ ↑n ↑e)) *
            g n ∂PhyslibColdAtoms.Scattering.solidAngle)
    (∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      PhyslibColdAtoms.Scattering.waveSum f e n * g n ∂PhyslibColdAtoms.Scattering.solidAngle)
```

Hypotheses:

- `hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖`
- `hg : Continuous g`

### `PhyslibColdAtoms.Scattering.integral_waveSum_mul_legendre`

The amplitude, projected on one wave.

```lean
theorem PhyslibColdAtoms.Scattering.integral_waveSum_mul_legendre {f : ℕ → ℂ}
  (hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖) (m : ℕ)
  (e e' : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      PhyslibColdAtoms.Scattering.waveSum f e n *
        ↑(PhyslibColdAtoms.Scattering.legendre m
            (inner ℝ ↑n ↑e')) ∂PhyslibColdAtoms.Scattering.solidAngle =
    4 * ↑Real.pi * f m * ↑(PhyslibColdAtoms.Scattering.legendre m (inner ℝ ↑e ↑e'))
```

Hypotheses:

- `hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖`

### `PhyslibColdAtoms.Scattering.integral_waveSum_mul_conj`

**The optical theorem between two beams**: `∫ f(e → n) conj f(e' → n) dΩ(n) = (4π/k) Im f(e → e')`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_waveSum_mul_conj {f : ℕ → ℂ}
  (hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖) {k : ℝ} (hk : 0 < k)
  (hu : ∀ (l : ℕ), (f l).im = k * ‖f l‖ ^ 2) (e e' : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      PhyslibColdAtoms.Scattering.waveSum f e n *
        (starRingEnd ℂ)
          (PhyslibColdAtoms.Scattering.waveSum f e' n) ∂PhyslibColdAtoms.Scattering.solidAngle =
    ↑(4 * Real.pi / k * (PhyslibColdAtoms.Scattering.waveSum f e e').im)
```

Hypotheses:

- `hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖`
- `hk : 0 < k`
- `hu : ∀ (l : ℕ), (f l).im = k * ‖f l‖ ^ 2`

### `PhyslibColdAtoms.Scattering.integral_norm_sq_waveSum`

**The optical theorem**: the scattered atoms in all directions, `∫ |f(e → n)|² dΩ(n) = (4π/k) Im f(e → e)`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_norm_sq_waveSum {f : ℕ → ℂ}
  (hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖) {k : ℝ} (hk : 0 < k)
  (hu : ∀ (l : ℕ), (f l).im = k * ‖f l‖ ^ 2) (e : ↑PhyslibColdAtoms.Scattering.Direction) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ‖PhyslibColdAtoms.Scattering.waveSum f e n‖ ^ 2 ∂PhyslibColdAtoms.Scattering.solidAngle =
    4 * Real.pi / k * (PhyslibColdAtoms.Scattering.waveSum f e e).im
```

Hypotheses:

- `hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖`
- `hk : 0 < k`
- `hu : ∀ (l : ℕ), (f l).im = k * ‖f l‖ ^ 2`

### `PhyslibColdAtoms.Scattering.integral_norm_sq_add_scattered`

**No atoms are lost on a sphere of momenta**: the beam `g` and the scattered atoms
`(ik/2π) ∫ g(e) f(e → n) dΩ(e)`, with their interference, hold as many atoms as the beam.

```lean
theorem PhyslibColdAtoms.Scattering.integral_norm_sq_add_scattered {f : ℕ → ℂ}
  (hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖) {k : ℝ} (hk : 0 < k)
  (hu : ∀ (l : ℕ), (f l).im = k * ‖f l‖ ^ 2) {g : ↑PhyslibColdAtoms.Scattering.Direction → ℂ}
  (hg : Continuous g) :
  ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ‖g n +
            Complex.I * ↑k / (2 * ↑Real.pi) *
              ∫ (e : ↑PhyslibColdAtoms.Scattering.Direction),
                g e *
                  PhyslibColdAtoms.Scattering.waveSum f e
                    n ∂PhyslibColdAtoms.Scattering.solidAngle‖ ^
        2 ∂PhyslibColdAtoms.Scattering.solidAngle =
    ∫ (n : ↑PhyslibColdAtoms.Scattering.Direction),
      ‖g n‖ ^ 2 ∂PhyslibColdAtoms.Scattering.solidAngle
```

Hypotheses:

- `hs : Summable fun l => (2 * ↑l + 1) * ‖f l‖`
- `hk : 0 < k`
- `hu : ∀ (l : ℕ), (f l).im = k * ‖f l‖ ^ 2`
- `hg : Continuous g`
