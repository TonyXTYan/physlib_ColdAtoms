# A phase scan with two inefficient detectors

Module `PhyslibColdAtoms.Scattering.LadderFringe`, source [`PhyslibColdAtoms/Scattering/LadderFringe.lean`](../../../PhyslibColdAtoms/Scattering/LadderFringe.lean).

## Overview

Hold the drive and the calibration offset fixed on each arm. A phase
scan changes only the interference between the two occupied inputs.
A miss gives a positive score, so independent 85% detection reduces
the complex coefficient by the square of the efficiency. Singles and
double misses change only the background.

## Key results

* `ladderScore_scan` gives the exact raw correlation, even when both
  incident amplitudes vanish.
* `KickSelection.pulse_scan` keeps the frequency of every rung fixed.
* `KickSelection.single_scan` shows that a one-sided negative click has
  constant weight across the scan. `KickSelection.single_calibrated`
  bounds that weight even if the calibration varies.

## Hypotheses

One calibrated square pulse per arm, with the duration and the frequency
bounds of the full Bragg ladder. The two arms may have different drives
and detunings. Only rung one has negative score. The result does not
allow a new calibration error at every phase.

### `PhyslibColdAtoms.Scattering.KickSetting.scan`

Increase the actual and intended phases by the same amount.

```lean
def PhyslibColdAtoms.Scattering.KickSetting.scan (p : PhyslibColdAtoms.Scattering.KickSetting 0)
  (a : ℝ) : PhyslibColdAtoms.Scattering.KickSetting a
```

Definition:

```lean
def KickSetting.scan (p : KickSetting 0) (a : ℝ) : KickSetting a :=
  ⟨p.drive, p.phase + a, by simpa using p.calibration⟩
```

### `PhyslibColdAtoms.Scattering.KickSetting.scan_zero`

The zero setting is exactly the original calibrated pulse.

```lean
theorem PhyslibColdAtoms.Scattering.KickSetting.scan_zero (p : PhyslibColdAtoms.Scattering.KickSetting 0) :
  p.scan 0 = p
```

### `PhyslibColdAtoms.Scattering.KickSetting.nominal_scan`

A scan with no initial error is nominal at every phase.

```lean
theorem PhyslibColdAtoms.Scattering.KickSetting.nominal_scan (a : ℝ) :
  (PhyslibColdAtoms.Scattering.KickSetting.nominal 0).scan a =
    PhyslibColdAtoms.Scattering.KickSetting.nominal a
```

### `PhyslibColdAtoms.Scattering.ladderBackground`

Phase-independent part of the joint score, including single and double misses.

```lean
def PhyslibColdAtoms.Scattering.ladderBackground (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0)
  (u w : ℂ) : ℝ
```

Definition:

```lean
def ladderBackground : ℝ :=
  (17/20)^2 * BraggPair.scoreBackground p q u w +
    ((17/20)*(3/20)*(BraggPair.singleScore p u w + BraggPair.singleScore q u w) +
      (3/20)^2 * (‖u‖^2 + ‖w‖^2))
```

### `PhyslibColdAtoms.Scattering.ladderCoefficient`

The interference term needs a detection at both stations.

```lean
def PhyslibColdAtoms.Scattering.ladderCoefficient (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0)
  (u w : ℂ) : ℂ
```

Definition:

```lean
def ladderCoefficient : ℂ :=
  (((17/20)^2 : ℝ) : ℂ) * BraggPair.scoreCoefficient p q u w
```

### `PhyslibColdAtoms.Scattering.ladderScore_scan`

Exact product score after detector loss on a pair of ladders.
The amplitudes may have any relative phase and weight.

```lean
theorem PhyslibColdAtoms.Scattering.ladderScore_scan (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0)
  (u w : ℂ) (a b : ℝ) :
  PhyslibColdAtoms.Scattering.ladderScore (p.scan a) (q.scan b) u w =
    PhyslibQuantumMechanics.Bell.fringe (PhyslibColdAtoms.Scattering.ladderBackground p q u w)
      (PhyslibColdAtoms.Scattering.ladderCoefficient p q u w) a b
```

### `PhyslibColdAtoms.Scattering.KickSelection.pulse_scan`

The scan commutes with constructing a pulse from a local momentum.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.pulse_scan (S : PhyslibColdAtoms.Scattering.KickSelection)
  (p : PhyslibColdAtoms.Scattering.KickSetting 0) (a : ℝ) (k : PhyslibColdAtoms.Scattering.Space3) :
  S.pulse (p.scan a) k = (S.pulse p k).scan a
```

### `PhyslibColdAtoms.Scattering.KickSelection.single_scan`

One-sided admissions contribute a constant negative-click weight.
The partner's setting drops out before integration.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.single_scan
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p : PhyslibColdAtoms.Scattering.KickSetting 0)
  (s : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (a : ℝ) : S.single s (p.scan a) x (some 1) = S.single s p x (some 1)
```

### `PhyslibColdAtoms.Scattering.KickSelection.single_calibrated`

At most 43.35% of one-sided admissions give a negative click on
the active arm. This uses its calibration even on unbalanced inputs.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.single_calibrated
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3) {α : ℝ}
  (l : PhyslibColdAtoms.Scattering.KickSetting α)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  S.single s l x (some 1) ≤ 0.4335 * PhyslibColdAtoms.Scattering.pairedWeight (S.solo s) x
```
