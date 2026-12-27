# Retained volume under opposite momentum shifts

Module `PhyslibColdAtoms.Scattering.StripOverlap`, source [`PhyslibColdAtoms/Scattering/StripOverlap.lean`](../../../PhyslibColdAtoms/Scattering/StripOverlap.lean).

## Overview

Contract each parallel strip by 0.999 about its own centre. This inner
box passes both tests. Its volume is 0.999³ times the original volume.
Conversely, the two shifts cannot take a label to different turns.
A jointly admitted label is therefore still on its original strip,
including its boundary.

## Key results

* `KickSelection.central_overlap` gives the joint volume and transverse
  bounds for a single pair of windows.
* `KickSelection.strips_overlap` gives the same fractional tolerance
  for all 901 strips together.

## Hypotheses

The two unit masses have half total momentum satisfying `SmallBoost`.
The filter centres are fixed in the laboratory. The shifts are used
only to describe which relative momenta these filters admit.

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
