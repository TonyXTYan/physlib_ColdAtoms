# A Bell test on two selected regions of momentum space

Module `PhyslibColdAtoms.Scattering.SelectedTrial`, source [`PhyslibColdAtoms/Scattering/SelectedTrial.lean`](../../../PhyslibColdAtoms/Scattering/SelectedTrial.lean).

## Overview

Pair each momentum `k` in a region `A` with `T k`, where `T` is a linear isometry of space
onto itself. A target packet need only agree on these paired modes. Both selected errors
are bounded by the distance from the target in all of momentum space.

## Key results

* `selectedTrialS_of_close` gives positive preparation weight and `S > 2` if the full
  error in the mean square norm is at most an eighth of the norm of the target on `A`.

## Hypotheses

For the physical measurement choose disjoint regions `A` and `T '' A`, and prepare the pair
in their union before choosing the settings. The algebraic estimate does not need disjointness.
Ideal local splitters mix corresponding modes. Both detectors have independent 85% efficiency
and assign `+1` to a missed atom, so every prepared pair counts.

### `PhyslibColdAtoms.Scattering.selectedTrialS`

CHSH for paired momenta at fixed settings `(0, π/2)` and `(3π/4, 5π/4)`.

```lean
def PhyslibColdAtoms.Scattering.selectedTrialS (A : Set PhyslibColdAtoms.Scattering.Space3)
  (T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℝ
```

Definition:

```lean
noncomputable def selectedTrialS (A : Set Space3) (T : Space3 ≃ₗᵢ[ℝ] Space3)
    (x : SquareIntegrable) : ℝ :=
  packetTrialS (volume.restrict A) x (fun k => x (T k)) (17 / 20) 0
```

### `PhyslibColdAtoms.Scattering.selectedTrialS_of_close`

Only the target amplitudes on the selected modes must agree. The actual packet may
differ even there, subject to a single bound on the full squared error.

```lean
theorem PhyslibColdAtoms.Scattering.selectedTrialS_of_close {A : Set PhyslibColdAtoms.Scattering.Space3}
  {T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3}
  {x y : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hs :
    ∀ᵐ (k : PhyslibColdAtoms.Scattering.Space3) ∂MeasureTheory.volume.restrict A, ↑↑y (T k) = ↑↑y k)
  (hp : 0 < ∫ (k : PhyslibColdAtoms.Scattering.Space3) in A, ‖↑↑y k‖ ^ 2)
  (he : ‖x - y‖ ^ 2 ≤ (∫ (k : PhyslibColdAtoms.Scattering.Space3) in A, ‖↑↑y k‖ ^ 2) / 64) :
  (0 <
      PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict A) ↑↑x fun k =>
        ↑↑x (T k)) ∧
    2 < PhyslibColdAtoms.Scattering.selectedTrialS A T x
```

Hypotheses:

- `hs : ∀ᵐ (k : PhyslibColdAtoms.Scattering.Space3) ∂MeasureTheory.volume.restrict A, ↑↑y (T k) = ↑↑y k`
- `hp : 0 < ∫ (k : PhyslibColdAtoms.Scattering.Space3) in A, ‖↑↑y k‖ ^ 2`
- `he : ‖x - y‖ ^ 2 ≤ (∫ (k : PhyslibColdAtoms.Scattering.Space3) in A, ‖↑↑y k‖ ^ 2) / 64`
