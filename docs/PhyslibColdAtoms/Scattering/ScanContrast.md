# A stronger fixed-phase score with shared calibration

Module `PhyslibColdAtoms.Scattering.ScanContrast`, source [`PhyslibColdAtoms/Scattering/ScanContrast.lean`](../../../PhyslibColdAtoms/Scattering/ScanContrast.lean).

## Overview

The fixed four phases select the real part of the complex coefficient.
Bound that part from below in the sign convention of the Bell sum.
A positive parameter trades a penalty on each unit of incident weight
against a penalty on the squared difference of the two inputs. Both
terms can be integrated over labels without dividing by a small weight.

The first-setting negative detections are the only one-sided penalty.
A calibrated pulse limits the negative fraction to 0.4335, even with
very different amplitudes on the two branches. This costs at most
1.734 per unit of one-sided weight in CHSH.

## Key results

* `ladderScore_scan_lower` gives the weighted local bound.
* `KickSelection.block_scan_lower` passes it to any block of labels.
* `KickSelection.boost_scan_margin` charges the one-sided events.
* `KickSelection.boost_calibrated_margin` keeps the smaller one-sided
  penalty even if only the separate pulse calibrations are available.

## Hypotheses

The scan holds the drive and calibration offset fixed on each arm.
The two local detunings can differ. The filters are chosen in advance
and the detectors are independent with efficiency 85%. Every pair
is counted. The last result allows different calibrations at each phase.

### `PhyslibColdAtoms.Scattering.ladderScore_scan_lower`

Local signed score at the original four phases. The parameter τ
can be chosen from a bound on the squared amplitude difference.

```lean
theorem PhyslibColdAtoms.Scattering.ladderScore_scan_lower
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) {τ : ℝ} (hτ : 0 < τ) :
  (2.08632 - 9195e-5 * τ) * (‖u‖ ^ 2 + ‖w‖ ^ 2) - (2.04355 + 9195e-5 / (2 * τ)) * ‖u - w‖ ^ 2 ≤
    PhyslibQuantumMechanics.Bell.bellS
      (fun a b => PhyslibColdAtoms.Scattering.ladderScore (p.scan a) (q.scan b) u w) 0 (Real.pi / 2)
      (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `hτ : 0 < τ`

### `PhyslibColdAtoms.Scattering.KickSelection.block_scan_lower`

The same local inequality holds on the entire accepted block,
including any relative labels where the incident weight vanishes.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.block_scan_lower
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) (W : Set PhyslibColdAtoms.Scattering.Space3)
  {τ : ℝ} (hτ : 0 < τ) :
  (2.08632 - 9195e-5 * τ) * PhyslibColdAtoms.Scattering.pairedWeight W x -
      (2.04355 + 9195e-5 / (2 * τ)) *
        ∫ (k : PhyslibColdAtoms.Scattering.Space3) in W,
          PhyslibColdAtoms.Scattering.kickDefect x k ≤
    S.blockScore s W x (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4))
      (q.scan (5 * Real.pi / 4))
```

Hypotheses:

- `hτ : 0 < τ`

### `PhyslibColdAtoms.Scattering.KickSelection.boost_calibrated_margin`

The calibrated one-sided penalty also applies to four independently
calibrated settings, without an assumption of a common drive.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_calibrated_margin
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) (a : PhyslibColdAtoms.Scattering.KickSetting 0)
  (b : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (c : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (d : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) {f «δ» ρ z : ℝ} (ho : S.Overlap s)
  (H : S.Budget s x f «δ» ρ) (hz : 0 ≤ z) (hm : z + (1.734 + z) * ρ ≤ 698e-4 - 2.555 * «δ») :
  2 + z * (S.seen s x / ‖x‖ ^ 2) ≤ S.boostCHSH s x a b c d
```

Hypotheses:

- `ho : S.Overlap s`
- `H : S.Budget s x f «δ» ρ`
- `hz : 0 ≤ z`
- `hm : z + (1.734 + z) * ρ ≤ 698e-4 - 2.555 * «δ»`

### `PhyslibColdAtoms.Scattering.KickSelection.boost_scan_margin`

Excess on all incident pairs, in units of the fraction admitted on
at least one side. Only the joint term needs shared calibration.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_scan_margin
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (p q : PhyslibColdAtoms.Scattering.KickSetting 0) {f «δ» ρ z : ℝ} (ho : S.Overlap s)
  (H : S.Budget s x f «δ» ρ) {τ : ℝ} (hτ : 0 < τ) (hz : 0 ≤ z)
  (hm : z + (1.734 + z) * ρ ≤ 8632e-5 - 9195e-5 * τ - (2.04355 + 9195e-5 / (2 * τ)) * «δ») :
  2 + z * (S.seen s x / ‖x‖ ^ 2) ≤
    S.boostCHSH s x (p.scan 0) (p.scan (Real.pi / 2)) (q.scan (3 * Real.pi / 4))
      (q.scan (5 * Real.pi / 4))
```

Hypotheses:

- `ho : S.Overlap s`
- `H : S.Budget s x f «δ» ρ`
- `hτ : 0 < τ`
- `hz : 0 ≤ z`
- `hm : z + (1.734 + z) * ρ ≤ 8632e-5 - 9195e-5 * τ - (2.04355 + 9195e-5 / (2 * τ)) * «δ»`
