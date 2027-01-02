# The difference between the hard-sphere packet and its outgoing approximation

Module `PhyslibColdAtoms.Scattering.SphereRemainder`, source [`PhyslibColdAtoms/Scattering/SphereRemainder.lean`](../../../PhyslibColdAtoms/Scattering/SphereRemainder.lean).

## Overview

Outside the unit hard sphere the two reduced radial waves have the same outgoing
part. Subtraction leaves a phase `−t k² − (1+r) k` which varies more rapidly
with wave number as time increases. Inside the core the actual wave vanishes
and the free reference remains, giving the phase `−t k² − 2k`.

## Key results

* `shellBeam_remainder` expresses the difference at every positive radius as one
  integral over the exact band of the packet.

## Hypotheses

The incoming state has radial amplitude `shellBeam`. The kinetic coefficient and
sphere radius equal one. There is no assumption on time in this identity.

### `PhyslibColdAtoms.Scattering.shellBeam_remainder`

The exact radial error uses the displacement `2` inside the sphere and
`1 + r` outside. The sine factor is evaluated at `k r` inside and `k` outside.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_remainder {r : ℝ} (hr : 0 < r)
  (n : ↑PhyslibColdAtoms.Scattering.Direction) (t : ℝ) :
  have L :=
    PhyslibColdAtoms.Scattering.LongTail.ofShortRange (PhyslibColdAtoms.Scattering.hardSphere 1 ⋯);
  ↑r *
      (L.wholePacket PhyslibColdAtoms.Scattering.shellBeam 1 t (r • ↑n) -
        PhyslibColdAtoms.Scattering.freePacket (L.outMomenta PhyslibColdAtoms.Scattering.shellBeam)
          1 t (r • ↑n)) =
    -(4 * ↑Real.pi) *
      ∫ (k : ℝ) in 1 / 8..3 / 8,
        PhyslibColdAtoms.Scattering.reversePhase (max 2 (1 + r)) t k *
          ↑(PhyslibColdAtoms.Scattering.beamBase k * Real.sin (k * min 1 r))
```

Hypotheses:

- `hr : 0 < r`
