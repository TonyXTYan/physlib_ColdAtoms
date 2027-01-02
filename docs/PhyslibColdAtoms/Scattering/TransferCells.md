# Approximating momentum transfers by cubic cells

Module `PhyslibColdAtoms.Scattering.TransferCells`, source [`PhyslibColdAtoms/Scattering/TransferCells.lean`](../../../PhyslibColdAtoms/Scattering/TransferCells.lean).

## Overview

For a reciprocal lattice of spacing `h`, assign every point the value at the
nearest lattice site. Each site accounts for a cube of volume `h³`. In three
dimensions the distance to the centre is at most `h`. A local bound on the
variation of the integrand then controls the error on a ball.

## Key results

* `integral_sample` converts the integral of a sampled function to a lattice sum.
* `norm_sub_nearest_le` bounds the distance to the selected lattice site.
* `interior_error_le` bounds the integrated error, including the cell of the
  omitted zero transfer.

## Hypotheses

The lattice spacing is positive and the sampled values are summable. The
interior estimate takes an integrable function with a Lipschitz bound on
the ball enlarged by one spacing. The zero transfer is excluded from the
sum because it leaves the incident pair in its original state.

### `PhyslibColdAtoms.BoxSum.nearest`

Integer index of the nearest lattice point, rounding each coordinate
after division by the spacing. Ties use the convention of `cell`.

```lean
def PhyslibColdAtoms.BoxSum.nearest (h : ℝ) (x : PhyslibColdAtoms.Scattering.Space3) : Fin 3 → ℤ
```

Definition:

```lean
def nearest (h : ℝ) (x : Space3) : Fin 3 → ℤ :=
  cell (h⁻¹ • (fun i => x i))
```

### `PhyslibColdAtoms.BoxSum.sample`

The value at the nearest site, constant throughout its cubic cell.

```lean
def PhyslibColdAtoms.BoxSum.sample (u : (Fin 3 → ℤ) → ℝ) (h : ℝ)
  (x : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
def sample (u : (Fin 3 → ℤ) → ℝ) (h : ℝ) (x : Space3) : ℝ :=
  u (nearest h x)
```

### `PhyslibColdAtoms.BoxSum.integrable_sample`

Summable lattice values give an integrable function on the cubic cells.

```lean
theorem PhyslibColdAtoms.BoxSum.integrable_sample {u : (Fin 3 → ℤ) → ℝ} {h : ℝ} (hh : 0 < h)
  (hu : Summable u) :
  MeasureTheory.Integrable (PhyslibColdAtoms.BoxSum.sample u h) MeasureTheory.volume
```

Hypotheses:

- `hh : 0 < h`
- `hu : Summable u`

### `PhyslibColdAtoms.BoxSum.integral_sample`

**Cell volume times lattice sum.** The identity holds for signed values
and counts the entire volume of each cell.

```lean
theorem PhyslibColdAtoms.BoxSum.integral_sample {u : (Fin 3 → ℤ) → ℝ} {h : ℝ} (hh : 0 < h)
  (hu : Summable u) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.BoxSum.sample u h x =
    h ^ 3 * ∑' (n : Fin 3 → ℤ), u n
```

Hypotheses:

- `hh : 0 < h`
- `hu : Summable u`

### `PhyslibColdAtoms.BoxSum.norm_sub_nearest_le`

In three dimensions the half diagonal of a cubic cell is smaller than
the lattice spacing.

```lean
theorem PhyslibColdAtoms.BoxSum.norm_sub_nearest_le {h : ℝ} (hh : 0 < h)
  (x : PhyslibColdAtoms.Scattering.Space3) :
  ‖x - PhyslibColdAtoms.BoxSum.point h (PhyslibColdAtoms.BoxSum.nearest h x)‖ ≤ h
```

Hypotheses:

- `hh : 0 < h`

### `PhyslibColdAtoms.BoxSum.interior_error_le`

**Error inside a ball for nonzero transfers.** The first term is the
volume of the ball times the variation within one cell. The second term
accounts for setting the sample at the incident mode to zero.

```lean
theorem PhyslibColdAtoms.BoxSum.interior_error_le {F : PhyslibColdAtoms.Scattering.Space3 → ℝ} {h R D : ℝ}
  (hh : 0 < h) (hR : 0 < R) (hD : 0 ≤ D) (hF : MeasureTheory.Integrable F MeasureTheory.volume)
  (hs : Summable (PhyslibColdAtoms.BoxSum.transfer F h))
  (hLip :
    ∀ (x y : PhyslibColdAtoms.Scattering.Space3),
      ‖x‖ ≤ R + h → ‖y‖ ≤ R + h → ‖F x - F y‖ ≤ D * ‖x - y‖) :
  ∫ (x : PhyslibColdAtoms.Scattering.Space3) in Metric.ball 0 R,
      ‖PhyslibColdAtoms.BoxSum.sample (PhyslibColdAtoms.BoxSum.transfer F h) h x - F x‖ ≤
    4 * Real.pi / 3 * R ^ 3 * (D * h) + h ^ 3 * ‖F 0‖
```

Hypotheses:

- `hh : 0 < h`
- `hR : 0 < R`
- `hD : 0 ≤ D`
- `hF : MeasureTheory.Integrable F MeasureTheory.volume`
- `hs : Summable (PhyslibColdAtoms.BoxSum.transfer F h)`
- `hLip : ∀ (x y : PhyslibColdAtoms.Scattering.Space3), ‖x‖ ≤ R + h → ‖y‖ ≤ R + h → ‖F x - F y‖ ≤ D * ‖x - y‖`
