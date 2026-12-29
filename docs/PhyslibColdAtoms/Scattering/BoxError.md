# The leading collision rate in a finite periodic cube

Module `PhyslibColdAtoms.Scattering.BoxError`, source [`PhyslibColdAtoms/Scattering/BoxError.lean`](../../../PhyslibColdAtoms/Scattering/BoxError.lean).

## Overview

The continuum coefficient at unit volume integrates over all outgoing wave
vectors. The periodic cube samples that integral at spacing h = 2π/L and
omits the incident channel. Its error has three contributions. Inside radius R
use the variation of the probability over one cell. Restore the missing cell
at zero transfer separately. Outside the ball use the inverse fourth power
bound on both the lattice and the continuum.

A second error comes from using only a finite set of transfers. Both errors
include the conversion from a transfer integral to a rate coefficient,
division by (2π)³t.

## Key results

* `cutoffError` bounds the effect of omitting transfers beyond Q.
* `latticeError` gives the contributions inside and outside radius R.
* `boxRate_error_le` compares the full lattice rate with the continuum rate.
* `spatialError_refine` quantifies the effect of increasing both radii and
  reducing the spacing at fixed time.

## Hypotheses

The reduced mass, box side and observation time are positive. The contact
coupling is real. Both radii are at least twice the spacing. The cut-off Q
and the inner edge R − h of the exterior estimate must each be at least
four times the incident wave number. These are leading probabilities.

### `PhyslibColdAtoms.Scattering.RelativeStates.cutoffError`

Upper bound on the rate coefficient lost by truncating the transfer
lattice, using the inverse fourth power estimate beyond Q.

```lean
def PhyslibColdAtoms.Scattering.RelativeStates.cutoffError (μ g t Q : ℝ) : ℝ
```

Definition:

```lean
def cutoffError (μ g t Q : ℝ) : ℝ :=
  1 / (2 * π) ^ 3 * (81 * π * tailConstant μ g / (2 * Q)) / t
```

### `PhyslibColdAtoms.Scattering.RelativeStates.latticeError`

Error bound for replacing the full transfer lattice by the continuum.
The three terms come from variation within cells, the omitted incident
channel and the exterior of the ball.

```lean
def PhyslibColdAtoms.Scattering.RelativeStates.latticeError (μ : ℝ)
  (K : PhyslibColdAtoms.Scattering.Space3) (g t h R : ℝ) : ℝ
```

Definition:

```lean
def latticeError (μ : ℝ) (K : Space3) (g t h R : ℝ) : ℝ :=
  1 / (2 * π) ^ 3 * (4 * π / 3 * R ^ 3 * (kernelSlope μ K g t (R + h) * h) +
    h ^ 3 * (g ^ 2 * (t / ℏ) ^ 2) + 68 * π * tailConstant μ g / R) / t
```

### `PhyslibColdAtoms.Scattering.RelativeStates.transfer_cutoff_le`

**Removing the cut-off at fixed spacing and time.** The left side compares
two leading rate coefficients. Each nonzero transfer through Q must be present
in the finite sum. The bound is independent of which higher modes are kept.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.transfer_cutoff_le {μ t h Q : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} (hμ : 0 < μ) (g : ℝ) (ht : 0 < t) (hh : 0 < h)
  (hQ : 2 * h ≤ Q) (hK : 4 * ‖K‖ ≤ Q) {S : Finset (Fin 3 → ℤ)}
  (hS : PhyslibColdAtoms.BoxSum.Covers h Q S) :
  have u :=
    PhyslibColdAtoms.BoxSum.transfer
      (PhyslibColdAtoms.Scattering.RelativeStates.probability μ K g t) h;
  |1 / (2 * Real.pi) ^ 3 * (h ^ 3 * ∑ n ∈ S, u n) / t -
        1 / (2 * Real.pi) ^ 3 * (h ^ 3 * ∑' (n : Fin 3 → ℤ), u n) / t| ≤
    PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q
```

Hypotheses:

- `hμ : 0 < μ`
- `ht : 0 < t`
- `hh : 0 < h`
- `hQ : 2 * h ≤ Q`
- `hK : 4 * ‖K‖ ≤ Q`
- `hS : PhyslibColdAtoms.BoxSum.Covers h Q S`

### `PhyslibColdAtoms.Scattering.RelativeStates.boxRate_error_le`

**Finite box at fixed time.** After multiplication by the volume, the
leading rate summed over all nonzero transfers differs from its continuum
integral by at most the stated lattice error. The radius R is free.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.boxRate_error_le {μ L t R : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} (hμ : 0 < μ) (g : ℝ) (hL : 0 < L) (ht : 0 < t)
  (hR : 2 * (2 * Real.pi / L) ≤ R) (hK : 4 * ‖K‖ ≤ R - 2 * Real.pi / L) :
  |L ^ 3 * PhyslibColdAtoms.Scattering.RelativeStates.boxRate μ K g L t -
        PhyslibColdAtoms.Scattering.RelativeStates.rate μ 1
          (PhyslibColdAtoms.Bogoliubov.kinetic μ ‖K‖) (fun x => ↑g) t| ≤
    PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t (2 * Real.pi / L) R
```

Hypotheses:

- `hμ : 0 < μ`
- `hL : 0 < L`
- `ht : 0 < t`
- `hR : 2 * (2 * Real.pi / L) ≤ R`
- `hK : 4 * ‖K‖ ≤ R - 2 * Real.pi / L`

### `PhyslibColdAtoms.Scattering.RelativeStates.spatialError_refine`

At fixed time, multiplying both radii by r and reducing the lattice spacing
by r⁵ reduces the combined spatial error bound by at least a factor of r.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.spatialError_refine {μ t h R r : ℝ} (hμ : 0 < μ)
  (K : PhyslibColdAtoms.Scattering.Space3) (g : ℝ) (ht : 0 < t) (hh : 0 < h) (hR : 0 < R) (Q : ℝ)
  (hr : 1 ≤ r) :
  PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t (r * Q) +
      PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t (h / r ^ 5) (r * R) ≤
    (PhyslibColdAtoms.Scattering.RelativeStates.cutoffError μ g t Q +
        PhyslibColdAtoms.Scattering.RelativeStates.latticeError μ K g t h R) /
      r
```

Hypotheses:

- `hμ : 0 < μ`
- `ht : 0 < t`
- `hh : 0 < h`
- `hR : 0 < R`
- `hr : 1 ≤ r`
