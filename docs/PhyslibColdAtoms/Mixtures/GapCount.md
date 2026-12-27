# Counting transfers in an energy interval

Module `PhyslibColdAtoms.Mixtures.GapCount`, source [`PhyslibColdAtoms/Mixtures/GapCount.lean`](../../../PhyslibColdAtoms/Mixtures/GapCount.lean).

## Overview

For free kinetic energies, a transfer changes the relative energy by
ħ²/(2μ) times the change in the squared length of the relative wave
vector. A bound on the number of lattice sites in a spherical shell
therefore controls the number of transfers with energy gap within r
of any chosen energy y.

For a fixed final wave number bound B the estimate grows linearly
with r, plus a term due to the variation across each lattice cell.
It is uniform in the centre of the interval and in the incident state.

## Key results

* `transferGap_count_le` gives the count for any finite set of transfers.

## Hypotheses

The reduced mass μ and spacing h are positive. The half-width r may
be zero. Each final relative wave number is at most B, with h ≤ B.
No separation of the energy levels is assumed.

### `PhyslibColdAtoms.Mixtures.Contact.transferGap_count_le`

**Number of transfers with energy gap within r of y.** The leading
term is proportional to the volume and to r. The second term counts
the possible loss in resolution from the spacing h.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.transferGap_count_le {μ h B r : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} {A : Finset (Fin 3 → ℤ)} (hμ : 0 < μ) (hh : 0 < h)
  (hB : h ≤ B) (hr : 0 ≤ r) (hK : ∀ q ∈ A, ‖K + PhyslibColdAtoms.BoxSum.point h q‖ ≤ B) (y : ℝ) :
  ↑{q ∈ A | |y - PhyslibColdAtoms.Mixtures.Contact.transferGap μ K h q| ≤ r}.card ≤
    8 * Real.pi * B * (2 * μ / ↑Constants.ℏ ^ 2) / h ^ 3 * r + 24 * Real.pi * B ^ 2 / h ^ 2
```

Hypotheses:

- `hμ : 0 < μ`
- `hh : 0 < h`
- `hB : h ≤ B`
- `hr : 0 ≤ r`
- `hK : ∀ q ∈ A, ‖K + PhyslibColdAtoms.BoxSum.point h q‖ ≤ B`
