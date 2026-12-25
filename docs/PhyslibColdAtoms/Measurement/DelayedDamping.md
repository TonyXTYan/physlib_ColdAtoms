# Damping that comes too late

Module `PhyslibColdAtoms.Measurement.DelayedDamping`, source [`PhyslibColdAtoms/Measurement/DelayedDamping.lean`](../../../PhyslibColdAtoms/Measurement/DelayedDamping.lean).

## Overview

A feedback loop damps an amplitude with the gain `Γ`, but acts on what it saw a time `τ` ago:
`a'(t) = -Γ a(t - τ)`. A solution `a = e^{zt}` exists when `z + Γ e^{-zτ} = 0`. This equation has
infinitely many complex roots, and the loop is stable when all of them have a negative real part.

**The loop is stable exactly for `Γτ < π/2`.** At `Γτ = π/2` it oscillates for ever with a period of
four delays, and beyond it the oscillation grows.

## Key results

* `isMode_iff` : `e^{zt}` solves the equation if and only if `z + Γ e^{-zτ} = 0`.
* `re_neg` : for `0 < Γτ < π/2` every root has `Re z < 0`.
* `exists_growing` : for `Γτ > π/2` one has `Re z > 0`.
* `stable_iff` : both together, for `Γ, τ > 0`.
* `oscillates` : at `Γτ = π/2`, `z = iΓ` is a root.

The step from the roots to all solutions of the equation with delay is not taken here.

## References

* N. D. Hayes, *Roots of the transcendental equation associated with a certain difference-differential
  equation*, J. London Math. Soc. 25, 226 (1950).

### `PhyslibColdAtoms.DelayedDamping.IsRate`

The equation for the rates of a damping `Γ` that acts after the delay `τ`.

```lean
def PhyslibColdAtoms.DelayedDamping.IsRate (Γ τ : ℝ) (z : ℂ) : Prop
```

Definition:

```lean
def IsRate (Γ τ : ℝ) (z : ℂ) : Prop := z + Γ * Complex.exp (-(z * τ)) = 0
```

### `PhyslibColdAtoms.DelayedDamping.isMode_iff`

**The exponentials that solve `a'(t) = -Γ a(t - τ)`.**

```lean
theorem PhyslibColdAtoms.DelayedDamping.isMode_iff {Γ τ : ℝ} {z : ℂ} :
  (∀ (t : ℝ), HasDerivAt (fun t => Complex.exp (z * ↑t)) (-(↑Γ * Complex.exp (z * ↑(t - τ)))) t) ↔
    PhyslibColdAtoms.DelayedDamping.IsRate Γ τ z
```

### `PhyslibColdAtoms.DelayedDamping.isRate_iff`

Real and imaginary part.

```lean
theorem PhyslibColdAtoms.DelayedDamping.isRate_iff {Γ τ : ℝ} {z : ℂ} :
  PhyslibColdAtoms.DelayedDamping.IsRate Γ τ z ↔
    z.re = -(Γ * Real.exp (-(z.re * τ)) * Real.cos (z.im * τ)) ∧
      z.im = Γ * Real.exp (-(z.re * τ)) * Real.sin (z.im * τ)
```

### `PhyslibColdAtoms.DelayedDamping.re_neg`

**A short delay does no harm**: for `Γτ < π/2` every rate has a negative real part.

```lean
theorem PhyslibColdAtoms.DelayedDamping.re_neg {Γ τ : ℝ} {z : ℂ} (hΓ : 0 < Γ) (hτ : 0 < τ)
  (h : Γ * τ < Real.pi / 2) (hz : PhyslibColdAtoms.DelayedDamping.IsRate Γ τ z) : z.re < 0
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hτ : 0 < τ`
- `h : Γ * τ < Real.pi / 2`
- `hz : PhyslibColdAtoms.DelayedDamping.IsRate Γ τ z`

### `PhyslibColdAtoms.DelayedDamping.oscillates`

At `Γτ = π/2` the amplitude oscillates for ever, with a period of four delays.

```lean
theorem PhyslibColdAtoms.DelayedDamping.oscillates {Γ τ : ℝ} (h : Γ * τ = Real.pi / 2) :
  PhyslibColdAtoms.DelayedDamping.IsRate Γ τ (↑Γ * Complex.I)
```

Hypotheses:

- `h : Γ * τ = Real.pi / 2`

### `PhyslibColdAtoms.DelayedDamping.exists_growing`

**A longer delay makes the loop unstable**: for `Γτ > π/2` one rate has a positive real part.

```lean
theorem PhyslibColdAtoms.DelayedDamping.exists_growing {Γ τ : ℝ} (hτ : 0 < τ) (h : Real.pi / 2 < Γ * τ) :
  ∃ z, PhyslibColdAtoms.DelayedDamping.IsRate Γ τ z ∧ 0 < z.re
```

Hypotheses:

- `hτ : 0 < τ`
- `h : Real.pi / 2 < Γ * τ`

### `PhyslibColdAtoms.DelayedDamping.stable_iff`

**Hayes' criterion**: all rates have a negative real part exactly for `Γτ < π/2`.

```lean
theorem PhyslibColdAtoms.DelayedDamping.stable_iff {Γ τ : ℝ} (hΓ : 0 < Γ) (hτ : 0 < τ) :
  (∀ (z : ℂ), PhyslibColdAtoms.DelayedDamping.IsRate Γ τ z → z.re < 0) ↔ Γ * τ < Real.pi / 2
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hτ : 0 < τ`
