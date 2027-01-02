# Errors from a finite set of momentum transfers and a finite box

Module `PhyslibColdAtoms.Scattering.TransferError`, source [`PhyslibColdAtoms/Scattering/TransferError.lean`](../../../PhyslibColdAtoms/Scattering/TransferError.lean).

## Overview

Two approximations enter a transfer sum. Keeping only finitely many lattice
points loses the tail beyond a physical cut-off Q. Replacing the full lattice
by a continuum changes the values within each cell and restores the omitted
incident mode. A second radius R separates the region where a local Lipschitz
estimate is useful from the region where decay suffices. It can be chosen
independently of Q.

## Key results

* `covers_cutoffCube` constructs a finite set containing all required modes.
* `cutoff_error_le` bounds the omitted sum by a constant divided by Q.
* `lattice_error_le` bounds the error between the full sum and the integral.

## Hypotheses

The summand may depend on direction. Its values at nonzero sites are summable
and its magnitude is bounded by C/‖x‖⁴ in the specified exterior region.
The lattice estimate also assumes integrability and a Lipschitz bound out to
R + h. The spacing h is positive and at most half the relevant radius.

### `PhyslibColdAtoms.BoxSum.Covers`

A cut-off Q requires every nonzero transfer of length at most Q.
Extra sites are allowed, and membership of the zero site is immaterial.

```lean
def PhyslibColdAtoms.BoxSum.Covers (h Q : ℝ) (S : Finset (Fin 3 → ℤ)) : Prop
```

Definition:

```lean
def Covers (h Q : ℝ) (S : Finset (Fin 3 → ℤ)) : Prop :=
  ∀ n : Fin 3 → ℤ, n ≠ 0 → ‖point h n‖ ≤ Q → n ∈ S
```

### `PhyslibColdAtoms.BoxSum.cutoffCube`

A finite cube of transfer labels with half-width ⌈Q/h⌉ in each direction.

```lean
def PhyslibColdAtoms.BoxSum.cutoffCube (h Q : ℝ) : Finset (Fin 3 → ℤ)
```

Definition:

```lean
def cutoffCube (h Q : ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(⌈Q / h⌉₊ : ℤ)) (⌈Q / h⌉₊ : ℤ)
```

### `PhyslibColdAtoms.BoxSum.covers_cutoffCube`

The cube at spacing h includes the whole ball of radius Q.

```lean
theorem PhyslibColdAtoms.BoxSum.covers_cutoffCube {h : ℝ} (hh : 0 < h) (Q : ℝ) :
  PhyslibColdAtoms.BoxSum.Covers h Q (PhyslibColdAtoms.BoxSum.cutoffCube h Q)
```

Hypotheses:

- `hh : 0 < h`

### `PhyslibColdAtoms.BoxSum.cutoff_error_le`

**Error from truncation.** A missing site lies beyond Q. Its cell lies
outside Q/2 and every point in it is at most 3/2 times as far from the origin
as the site. Integrating this comparison gives the factor 8π(3/2)⁴.

```lean
theorem PhyslibColdAtoms.BoxSum.cutoff_error_le {h Q C : ℝ} {S : Finset (Fin 3 → ℤ)}
  {F : PhyslibColdAtoms.Scattering.Space3 → ℝ} (hh : 0 < h) (hQ : 2 * h ≤ Q) (hC : 0 ≤ C)
  (hS : PhyslibColdAtoms.BoxSum.Covers h Q S) (hs : Summable (PhyslibColdAtoms.BoxSum.transfer F h))
  (hb : ∀ (x : PhyslibColdAtoms.Scattering.Space3), Q ≤ ‖x‖ → ‖F x‖ ≤ C / ‖x‖ ^ 4) :
  |h ^ 3 * ∑ n ∈ S, PhyslibColdAtoms.BoxSum.transfer F h n -
        h ^ 3 * ∑' (n : Fin 3 → ℤ), PhyslibColdAtoms.BoxSum.transfer F h n| ≤
    81 * Real.pi * C / (2 * Q)
```

Hypotheses:

- `hh : 0 < h`
- `hQ : 2 * h ≤ Q`
- `hC : 0 ≤ C`
- `hS : PhyslibColdAtoms.BoxSum.Covers h Q S`
- `hs : Summable (PhyslibColdAtoms.BoxSum.transfer F h)`
- `hb : ∀ (x : PhyslibColdAtoms.Scattering.Space3), Q ≤ ‖x‖ → ‖F x‖ ≤ C / ‖x‖ ^ 4`

### `PhyslibColdAtoms.BoxSum.lattice_error_le`

**Error from the reciprocal lattice.** The terms are the variation inside
the ball, the missing zero transfer and the combined exterior tails.
The bound holds for signed summands, without any rotational symmetry.

```lean
theorem PhyslibColdAtoms.BoxSum.lattice_error_le {h R D C : ℝ} {F : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hh : 0 < h) (hR : 2 * h ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
  (hF : MeasureTheory.Integrable F MeasureTheory.volume)
  (hs : Summable (PhyslibColdAtoms.BoxSum.transfer F h))
  (hb : ∀ (x : PhyslibColdAtoms.Scattering.Space3), R - h ≤ ‖x‖ → ‖F x‖ ≤ C / ‖x‖ ^ 4)
  (hLip :
    ∀ (x y : PhyslibColdAtoms.Scattering.Space3),
      ‖x‖ ≤ R + h → ‖y‖ ≤ R + h → ‖F x - F y‖ ≤ D * ‖x - y‖) :
  |h ^ 3 * ∑' (n : Fin 3 → ℤ), PhyslibColdAtoms.BoxSum.transfer F h n -
        ∫ (x : PhyslibColdAtoms.Scattering.Space3), F x| ≤
    4 * Real.pi / 3 * R ^ 3 * (D * h) + h ^ 3 * ‖F 0‖ + 68 * Real.pi * C / R
```

Hypotheses:

- `hh : 0 < h`
- `hR : 2 * h ≤ R`
- `hC : 0 ≤ C`
- `hD : 0 ≤ D`
- `hF : MeasureTheory.Integrable F MeasureTheory.volume`
- `hs : Summable (PhyslibColdAtoms.BoxSum.transfer F h)`
- `hb : ∀ (x : PhyslibColdAtoms.Scattering.Space3), R - h ≤ ‖x‖ → ‖F x‖ ≤ C / ‖x‖ ^ 4`
- `hLip : ∀ (x y : PhyslibColdAtoms.Scattering.Space3), ‖x‖ ≤ R + h → ‖y‖ ≤ R + h → ‖F x - F y‖ ≤ D * ‖x - y‖`
