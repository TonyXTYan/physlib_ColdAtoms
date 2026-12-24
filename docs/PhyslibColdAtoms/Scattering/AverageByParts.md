# A solution of the equation solves it on average

Module `PhyslibColdAtoms.Scattering.AverageByParts`, source [`PhyslibColdAtoms/Scattering/AverageByParts.lean`](../../../PhyslibColdAtoms/Scattering/AverageByParts.lean).

## Overview

A function whose slope has bounded slopes itself, close to every point, and that solves `Δg = W g` at
almost every point beyond the core, solves it on average: integrate by parts twice. The potential may
jump, so `g` need not have a continuous second derivative.

## Key results

* `solvesOnAverage_of_ae` : the statement above.
* `solvesOnAverage_of_contDiffAt` : the same for a classical solution with complex values.

### `PhyslibColdAtoms.Scattering.solvesOnAverage_of_ae`

**By parts, twice.** A function with a slope that has bounded slopes itself, close to every point
beyond the radius `c`, and that solves `Δg = Wg` at almost every point there, solves it on average.

```lean
theorem PhyslibColdAtoms.Scattering.solvesOnAverage_of_ae {W : ℝ → ℝ} {c : ℝ}
  {g : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hd : ∀ (x : PhyslibColdAtoms.Scattering.Space3), c < ‖x‖ → DifferentiableAt ℝ g x)
  (hD :
    ∀ (x : PhyslibColdAtoms.Scattering.Space3),
      c < ‖x‖ →
        ∃ C,
          ∀ᶠ (t : Set PhyslibColdAtoms.Scattering.Space3) in (nhds x).smallSets,
            PhyslibColdAtoms.Scattering.BoundedLip t (fderiv ℝ g) C)
  (he :
    ∀ᵐ (x : PhyslibColdAtoms.Scattering.Space3),
      c < ‖x‖ → DifferentiableAt ℝ (fderiv ℝ g) x ∧ Laplacian.laplacian g x = W ‖x‖ * g x) :
  PhyslibColdAtoms.Scattering.SolvesOnAverage W c g
```

Hypotheses:

- `hd : ∀ (x : PhyslibColdAtoms.Scattering.Space3), c < ‖x‖ → DifferentiableAt ℝ g x`
- `hD : ∀ (x : PhyslibColdAtoms.Scattering.Space3), c < ‖x‖ → ∃ C, ∀ᶠ (t : Set PhyslibColdAtoms.Scattering.Space3) in (nhds x).smallSets, PhyslibColdAtoms.Scattering.BoundedLip t (fderiv ℝ g) C`
- `he : ∀ᵐ (x : PhyslibColdAtoms.Scattering.Space3), c < ‖x‖ → DifferentiableAt ℝ (fderiv ℝ g) x ∧ Laplacian.laplacian g x = W ‖x‖ * g x`

### `PhyslibColdAtoms.Scattering.solvesOnAverage_of_contDiffAt`

**A classical solution is a solution on average**: `ψ` with two continuous derivatives and
`Δψ = Wψ` at every point beyond the radius `c`.

```lean
theorem PhyslibColdAtoms.Scattering.solvesOnAverage_of_contDiffAt {W : ℝ → ℝ} {c M : ℝ}
  (hW : PhyslibColdAtoms.Scattering.BoundedBy W M) {ψ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hψ : ∀ (x : PhyslibColdAtoms.Scattering.Space3), c < ‖x‖ → ContDiffAt ℝ 2 ψ x)
  (he :
    ∀ (x : PhyslibColdAtoms.Scattering.Space3),
      c < ‖x‖ → Laplacian.laplacian ψ x = ↑(W ‖x‖) * ψ x) :
  PhyslibColdAtoms.Scattering.SolvesOnAverage W c ψ
```

Hypotheses:

- `hW : PhyslibColdAtoms.Scattering.BoundedBy W M`
- `hψ : ∀ (x : PhyslibColdAtoms.Scattering.Space3), c < ‖x‖ → ContDiffAt ℝ 2 ψ x`
- `he : ∀ (x : PhyslibColdAtoms.Scattering.Space3), c < ‖x‖ → Laplacian.laplacian ψ x = ↑(W ‖x‖) * ψ x`
