# Comparing the two branches joined by one fixed Bragg kick

Module `PhyslibColdAtoms.Scattering.TranslatedShell`, source [`PhyslibColdAtoms/Scattering/TranslatedShell.lean`](../../../PhyslibColdAtoms/Scattering/TranslatedShell.lean).

## Overview

A translation changes kinetic energy across the accepted momenta. On
the thin window the two squared wave numbers differ by at most 10⁻¹¹.
Even after a flight of 10⁹ model time units this costs at most 0.01
radians of phase. The hard-sphere phase and radial amplitude also vary.

## Key results

* `translated_reference` bounds the pointwise difference of the two
  outgoing reference amplitudes including the free phases.
* `translated_settling` controls the actual momentum state in squared
  L² distance from that reference.

## Hypotheses

The hard sphere has radius one and kinetic coefficient one. The reference
is the outgoing state of the radial shell beam. The settling estimate
permits an absolute L² preparation error of 10⁻⁹ from that input. The
phase bound needs an upper time limit and the settling bound needs a
lower one.

### `PhyslibColdAtoms.Scattering.shellReference`

The outgoing reference in the laboratory frame at the pulse start.

```lean
def PhyslibColdAtoms.Scattering.shellReference (t : ℝ) (k : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def shellReference (t : ℝ) (k : Space3) : ℂ :=
  energyPhase 1 t ‖k‖ *
    (LongTail.ofShortRange (hardSphere 1 (by norm_num))).outMomenta shellBeam k
```

### `PhyslibColdAtoms.Scattering.norm_shellReference`

Free and hard-sphere phases do not change the modulus.

```lean
theorem PhyslibColdAtoms.Scattering.norm_shellReference (t : ℝ) (k : PhyslibColdAtoms.Scattering.Space3) :
  ‖PhyslibColdAtoms.Scattering.shellReference t k‖ = ‖PhyslibColdAtoms.Scattering.shellBeam k‖
```

### `PhyslibColdAtoms.Scattering.translated_reference`

Small change of kinetic and scattering phase across the paired modes.

```lean
theorem PhyslibColdAtoms.Scattering.translated_reference {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1000000000)
  {k : PhyslibColdAtoms.Scattering.Space3} (hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow) :
  ‖PhyslibColdAtoms.Scattering.shellReference t k -
        PhyslibColdAtoms.Scattering.shellReference t (k + PhyslibColdAtoms.Scattering.kickQ)‖ ≤
    11e-3
```

Hypotheses:

- `ht : 0 ≤ t`
- `hu : t ≤ 1000000000`
- `hk : k ∈ PhyslibColdAtoms.Scattering.kickWindow`

### `PhyslibColdAtoms.Scattering.translated_settling`

In the stated interval, the integrated squared discrepancy is small
compared with the weight even of this narrow window.

```lean
theorem PhyslibColdAtoms.Scattering.translated_settling {t : ℝ} (ht : 100000000 ≤ t)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  MeasureTheory.MemLp (PhyslibColdAtoms.Scattering.shellReference t) 2 MeasureTheory.volume ∧
    ∫ (k : PhyslibColdAtoms.Scattering.Space3),
        ‖↑↑(PhyslibColdAtoms.Scattering.sphereMeasurement t g) k -
              PhyslibColdAtoms.Scattering.shellReference t k‖ ^
          2 ≤
      2 / 10 ^ 18
```

Hypotheses:

- `ht : 100000000 ≤ t`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
