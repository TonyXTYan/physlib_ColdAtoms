# Comparing the two branches joined by one fixed Bragg kick

Module `PhyslibColdAtoms.Scattering.TranslatedShell`, source [`PhyslibColdAtoms/Scattering/TranslatedShell.lean`](../../../PhyslibColdAtoms/Scattering/TranslatedShell.lean).

## Overview

A translation changes kinetic energy across the accepted momenta. On
the central window the two squared wave numbers differ by at most 10⁻¹¹.
Even after a flight of 10⁹ model time units this costs at most 0.01
radians of phase. The hard-sphere phase and radial amplitude also vary.

## Key results

* `translated_reference_width` adds at most 0.0001 to the phase tolerance
  throughout the certified detuning range.
* `translated_reference_mod` specialises this to 0.01 radians modulo 2π.
* `translated_reference` applies the zero-turn case to the central window.
* `translated_settling` controls the actual momentum state in squared
  L² distance from that reference.

## Hypotheses

The hard sphere has radius one and kinetic coefficient one. The reference
is the outgoing state of the radial shell beam. The settling estimate
permits an absolute L² preparation error of 10⁻⁹ from that input. The
central window requires an upper time limit. For other selections the
phase condition is imposed modulo 2π. Settling needs a lower time limit.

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

### `PhyslibColdAtoms.Scattering.translated_reference_width`

Close free phases modulo a whole number of turns suffice even when
the unreduced kinetic phases differ greatly. The energy bound controls
the radial profile and the extra hard-sphere phase.

```lean
theorem PhyslibColdAtoms.Scattering.translated_reference_width {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ PhyslibColdAtoms.Scattering.transverseRegion)
  (hE : |‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2| ≤ 1 / 320000) {t h : ℝ} {m : ℤ}
  (hturn : |t * (‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) - 2 * Real.pi * ↑m| ≤ h) :
  ‖PhyslibColdAtoms.Scattering.shellReference t k -
        PhyslibColdAtoms.Scattering.shellReference t (k + PhyslibColdAtoms.Scattering.kickQ)‖ ≤
    h + 1e-4
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.transverseRegion`
- `hE : |‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2| ≤ 1 / 320000`
- `hturn : |t * (‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) - 2 * Real.pi * ↑m| ≤ h`

### `PhyslibColdAtoms.Scattering.translated_reference_mod`

With the original energy cut and phase tolerance of 0.01 radians,
the two reference amplitudes differ by at most 0.0101.

```lean
theorem PhyslibColdAtoms.Scattering.translated_reference_mod {k : PhyslibColdAtoms.Scattering.Space3}
  (hk : k ∈ PhyslibColdAtoms.Scattering.transverseRegion)
  (hE : |‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2| ≤ 283e-8) {t : ℝ} {m : ℤ}
  (hturn :
    |t * (‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) - 2 * Real.pi * ↑m| ≤ 1e-2) :
  ‖PhyslibColdAtoms.Scattering.shellReference t k -
        PhyslibColdAtoms.Scattering.shellReference t (k + PhyslibColdAtoms.Scattering.kickQ)‖ ≤
    101e-4
```

Hypotheses:

- `hk : k ∈ PhyslibColdAtoms.Scattering.transverseRegion`
- `hE : |‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2| ≤ 283e-8`
- `hturn : |t * (‖k‖ ^ 2 - ‖k + PhyslibColdAtoms.Scattering.kickQ‖ ^ 2) - 2 * Real.pi * ↑m| ≤ 1e-2`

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

### `PhyslibColdAtoms.Scattering.shellReference_memLp`

The outgoing reference is square integrable at every flight time.

```lean
theorem PhyslibColdAtoms.Scattering.shellReference_memLp (t : ℝ) :
  MeasureTheory.MemLp (PhyslibColdAtoms.Scattering.shellReference t) 2 MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.shellReference_distance`

The comparison in the rotating frame measures exactly the same
distance as the two momentum amplitudes in the laboratory frame.

```lean
theorem PhyslibColdAtoms.Scattering.shellReference_distance (t : ℝ) :
  ‖PhyslibColdAtoms.Scattering.sphereMeasurement t PhyslibColdAtoms.Scattering.shellInput -
        MeasureTheory.MemLp.toLp (PhyslibColdAtoms.Scattering.shellReference t) ⋯‖ =
    PhyslibColdAtoms.Scattering.shellDistance t
```

### `PhyslibColdAtoms.Scattering.translated_settling`

From time 10⁸ onwards the integrated squared discrepancy from the
outgoing reference is small even on the scale of the narrow window.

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
