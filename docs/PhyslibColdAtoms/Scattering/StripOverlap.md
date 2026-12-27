# Retained volume under opposite momentum shifts

Module `PhyslibColdAtoms.Scattering.StripOverlap`, source [`PhyslibColdAtoms/Scattering/StripOverlap.lean`](../../../PhyslibColdAtoms/Scattering/StripOverlap.lean).

## Overview

At time 10⁹ with phase half-width 0.01, the general strip geometry
recovers the original one-strip and 901-strip filters. In both cases
the same bound on half total momentum permits the local shifts. Each
contracted strip passes both tests and distinct turns remain separate.

## Key results

* `StripDesign.baseline_selection` identifies the 901-strip design with
  the original filter, including the boundaries of the strips.
* `KickSelection.central_overlap` gives the joint volume and transverse
  bounds for a single pair of windows.
* `KickSelection.strips_overlap` gives the same fractional tolerance
  for all 901 strips together.

## Hypotheses

The two unit masses have half total momentum satisfying `SmallBoost`.
The filter centres are fixed in the laboratory. The shifts are used
only to describe which relative momenta these filters admit.

### `PhyslibColdAtoms.Scattering.StripDesign.baseline`

The original 901 strips at time 10⁹ with residual phase at most
0.01 radians.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.baseline : PhyslibColdAtoms.Scattering.StripDesign
```

Definition:

```lean
def baseline : StripDesign where
  time := 1000000000
  width := 0.01
  radius := 450
  positive := by norm_num
  narrow := by norm_num
  fits := by norm_num; linarith only [Real.pi_lt_d4]
```

### `PhyslibColdAtoms.Scattering.StripDesign.baseline_allowed_iff`

The original sheared momentum condition is recovered exactly.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.baseline_allowed_iff
  {s : PhyslibColdAtoms.Scattering.Space3} :
  PhyslibColdAtoms.Scattering.StripDesign.baseline.Allowed s ↔
    PhyslibColdAtoms.Scattering.SmallBoost s
```

### `PhyslibColdAtoms.Scattering.StripDesign.baseline_selection`

The filter is precisely the earlier 901-strip selection.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.baseline_selection :
  PhyslibColdAtoms.Scattering.StripDesign.baseline.selection =
    PhyslibColdAtoms.Scattering.KickSelection.strips
```

### `PhyslibColdAtoms.Scattering.KickSelection.central_overlap`

The original two windows retain a jointly accepted inner box.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.central_overlap {s : PhyslibColdAtoms.Scattering.Space3}
  (hs : PhyslibColdAtoms.Scattering.SmallBoost s) :
  PhyslibColdAtoms.Scattering.KickSelection.central.Overlap s
```

Hypotheses:

- `hs : PhyslibColdAtoms.Scattering.SmallBoost s`

### `PhyslibColdAtoms.Scattering.KickSelection.strips_overlap`

All 901 strips retain the same fractional overlap. No ladder can
straddle two distinct turns, even when only its boundary is shared.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.strips_overlap {s : PhyslibColdAtoms.Scattering.Space3}
  (hs : PhyslibColdAtoms.Scattering.SmallBoost s) :
  PhyslibColdAtoms.Scattering.KickSelection.strips.Overlap s
```

Hypotheses:

- `hs : PhyslibColdAtoms.Scattering.SmallBoost s`
