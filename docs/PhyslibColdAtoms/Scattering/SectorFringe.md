# Phase scan of the full packet at fixed total momentum

Module `PhyslibColdAtoms.Scattering.SectorFringe`, source [`PhyslibColdAtoms/Scattering/SectorFringe.lean`](../../../PhyslibColdAtoms/Scattering/SectorFringe.lean).

## Overview

Add the weighted scores of all jointly accepted ladders. Their complex
coefficients have to be added with their phases intact. Only the real
background receives contributions from one-sided and rejected pairs.
Divide once by the entire incident weight.

## Key results

* `KickSelection.block_scan` integrates the exact interference term over
  any block of labels. Three integrable scores suffice to justify both
  coefficient integrals.
* `KickSelection.sector_scan` expresses the recorded correlation at
  total momentum 2s, including every outcome, as a single harmonic.

## Hypotheses

The local windows pass both input rungs together. The geometry stays
fixed across settings and each station varies only its phase. The two
arms use independent 85% detectors. The normalised interpretation needs
positive incident weight, although the identity also holds at zero.

### `PhyslibColdAtoms.Scattering.KickSelection.backgroundAt`

Local constant term with opposite Doppler shifts.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.backgroundAt
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (k : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
def backgroundAt (k : Space3) : ℝ :=
  ladderBackground (S.pulse p (k + s)) (S.pulse q (k + -s)) (x k) (x (k + kickQ))
```

### `PhyslibColdAtoms.Scattering.KickSelection.coefficientAt`

Local interference term in the convention exp(−i(a+b)).

```lean
def PhyslibColdAtoms.Scattering.KickSelection.coefficientAt
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (k : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
def coefficientAt (k : Space3) : ℂ :=
  ladderCoefficient (S.pulse p (k + s)) (S.pulse q (k + -s)) (x k) (x (k + kickQ))
```

### `PhyslibColdAtoms.Scattering.KickSelection.productAt_scan`

Pointwise fringe on a single jointly accepted ladder.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.productAt_scan
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (a b : ℝ)
  (k : PhyslibColdAtoms.Scattering.Space3) :
  S.productAt s (p.scan a) (q.scan b) x k =
    PhyslibQuantumMechanics.Bell.fringe (S.backgroundAt s p q x k) (S.coefficientAt s p q x k) a b
```

### `PhyslibColdAtoms.Scattering.KickSelection.integrable_block_coefficients`

Three phase pairs give integrable coefficients without a lower
bound on the weight of an individual ladder.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.integrable_block_coefficients
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (W : Set PhyslibColdAtoms.Scattering.Space3) :
  MeasureTheory.IntegrableOn (S.backgroundAt s p q x) W MeasureTheory.volume ∧
    MeasureTheory.IntegrableOn (S.coefficientAt s p q x) W MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.KickSelection.block_scan`

Integrate over relative momenta before taking a modulus or
normalising. This is the contribution from jointly admitted pairs.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.block_scan (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (W : Set PhyslibColdAtoms.Scattering.Space3)
  (a b : ℝ) :
  PhyslibColdAtoms.Scattering.clickProduct (S.block s W (p.scan a) (q.scan b) x) =
    PhyslibQuantumMechanics.Bell.fringe
      (∫ (k : PhyslibColdAtoms.Scattering.Space3) in W, S.backgroundAt s p q x k)
      (∫ (k : PhyslibColdAtoms.Scattering.Space3) in W, S.coefficientAt s p q x k) a b
```

### `PhyslibColdAtoms.Scattering.KickSelection.sectorBackground`

Baseline in a single sector. Outside the joint region the score
product is positive except for one-sided negative detections.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.sectorBackground
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℝ
```

Definition:

```lean
def sectorBackground : ℝ :=
  ((∫ k in S.joint s, S.backgroundAt s p q x k) +
    (‖x‖ ^ 2 - pairedWeight (S.joint s) x) -
    2 * (S.single s p x (some 1) + S.single (-s) q x (some 1))) / ‖x‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.KickSelection.sectorCoefficient`

Only joint admissions contribute to the sector's harmonic.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.sectorCoefficient
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℂ
```

Definition:

```lean
def sectorCoefficient : ℂ :=
  (∫ k in S.joint s, S.coefficientAt s p q x k) / ((‖x‖ ^ 2 : ℝ) : ℂ)
```

### `PhyslibColdAtoms.Scattering.KickSelection.sector_scan`

The full detector table at fixed total momentum gives exactly one
harmonic when the two local phase settings are scanned.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.sector_scan
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (h : S.Overlap s) (a b : ℝ) :
  PhyslibColdAtoms.Scattering.clickProduct (S.boostTable s x (p.scan a) (q.scan b)) =
    PhyslibQuantumMechanics.Bell.fringe (S.sectorBackground s p q x) (S.sectorCoefficient s p q x) a
      b
```

Hypotheses:

- `h : S.Overlap s`
