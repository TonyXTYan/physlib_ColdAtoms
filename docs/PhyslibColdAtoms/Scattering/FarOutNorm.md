# The size of the radial weight in the settling estimate

Module `PhyslibColdAtoms.Scattering.FarOutNorm`, source [`PhyslibColdAtoms/Scattering/FarOutNorm.lean`](../../../PhyslibColdAtoms/Scattering/FarOutNorm.lean).

## Overview

The source and the part of the free packet cut off near the core are both bounded by
multiples of `farOut`, the weight `(1 + r)⁻⁴`. In three dimensions its squared norm
is `4π` times the integral of `r² / (1 + r)⁸` from zero to infinity.

## Key results

* `norm_farOut_sq` evaluates the squared norm as `4π/105`.
* `norm_farOut_le_seven_twentieths_of_measure` bounds the norm by `7/20` on any part of space,
  in particular outside a hard core.

### `PhyslibColdAtoms.Scattering.norm_farOut_sq`

The squared norm of the weight in all of space.

```lean
theorem PhyslibColdAtoms.Scattering.norm_farOut_sq :
  ‖MeasureTheory.MemLp.toLp PhyslibColdAtoms.Scattering.farOut
          PhyslibColdAtoms.Scattering.memLp_farOut‖ ^
      2 =
    4 * Real.pi / 105
```

### `PhyslibColdAtoms.Scattering.norm_farOut_le_seven_twentieths`

A rational upper bound on the full norm.

```lean
theorem PhyslibColdAtoms.Scattering.norm_farOut_le_seven_twentieths :
  ‖MeasureTheory.MemLp.toLp PhyslibColdAtoms.Scattering.farOut
        PhyslibColdAtoms.Scattering.memLp_farOut‖ ≤
    7 / 20
```

### `PhyslibColdAtoms.Scattering.norm_farOut_le_seven_twentieths_of_measure`

The same bound holds after restricting to a measurable region, including the region
beyond the core.

```lean
theorem PhyslibColdAtoms.Scattering.norm_farOut_le_seven_twentieths_of_measure
  {μ : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3} (h : μ ≤ MeasureTheory.volume) :
  ‖MeasureTheory.MemLp.toLp PhyslibColdAtoms.Scattering.farOut ⋯‖ ≤ 7 / 20
```

Hypotheses:

- `h : μ ≤ MeasureTheory.volume`
