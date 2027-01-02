# A sufficient time to measure two transverse regions

Module `PhyslibColdAtoms.Scattering.TransverseClock`, source [`PhyslibColdAtoms/Scattering/TransverseClock.lean`](../../../PhyslibColdAtoms/Scattering/TransverseClock.lean).

## Overview

Restrict the measurement to two disjoint regions of momentum space. Only the
asymptotic amplitudes in the two regions need to agree under their pairing.
If the settling error plus the input error is at most one eighth of the
asymptotic norm on the first region, the pair has positive weight at the
time of selection and the test gives `S > 2`. The bound uses the full
time-dependent scattering state, including the part outside these regions.

## Key results

* `LongTail.selected_collision_trial` gives the error budget for any two
  regions paired by an orthogonal map. No global symmetry is required.
* `shellBeam_out_phase` evaluates the outgoing packet at every momentum.
* `transverse_clock` gives a numerical sufficient time for two balls of
  radius `1/32` centred at momentum `1/4` along the first and second axes.

## Hypotheses

One distinguishable pair at fixed total momentum. Selection precedes the
choice of settings. The ideal splitters mix paired modes at the same energy.
Each detector has efficiency 85%, independently, and a missed atom scores
`+1`. The CHSH value is conditional on preparing the pair in the two regions.
The numerical example uses a radial beam and a unit hard sphere. The beam
already has correlations. The threshold is conservative and gives no rate
of preparation per incident pair.

### `PhyslibColdAtoms.Scattering.LongTail.selected_collision_trial`

The selected pair has positive weight and violates the CHSH bound.
Use disjoint regions `A` and `T '' A` for a physical two-branch selection.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.selected_collision_trial
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R c k₁ k₂ M t : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hc : 0 < c)
  {A : Set PhyslibColdAtoms.Scattering.Space3}
  {T : PhyslibColdAtoms.Scattering.Space3 ≃ₗᵢ[ℝ] PhyslibColdAtoms.Scattering.Space3}
  {f g : PhyslibColdAtoms.Scattering.SquareIntegrable} {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hθ : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ)
  (hm : PhyslibColdAtoms.Scattering.RayBounds M θ)
  (hf :
    (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f =
      MeasureTheory.MemLp.toLp θ ⋯)
  (hs : ∀ᵐ (k : PhyslibColdAtoms.Scattering.Space3) ∂MeasureTheory.volume.restrict A, θ (T k) = θ k)
  (hp : 0 < ∫ (k : PhyslibColdAtoms.Scattering.Space3) in A, ‖θ k‖ ^ 2) (ht : 0 < t)
  (herr :
    (‖g - f‖ + L.settlingRate R D c k₁ k₂ * M / t) ^ 2 ≤
      (∫ (k : PhyslibColdAtoms.Scattering.Space3) in A, ‖θ k‖ ^ 2) / 64) :
  have x := PhyslibColdAtoms.Scattering.LongTail.measuredFlight hR hD hc t g;
  (0 <
      PhyslibColdAtoms.Scattering.branchWeight (MeasureTheory.volume.restrict A) ↑↑x fun k =>
        ↑↑x (T k)) ∧
    2 < PhyslibColdAtoms.Scattering.selectedTrialS A T x
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hc : 0 < c`
- `hθ : PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ`
- `hm : PhyslibColdAtoms.Scattering.RayBounds M θ`
- `hf : (PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) f = MeasureTheory.MemLp.toLp θ ⋯`
- `hs : ∀ᵐ (k : PhyslibColdAtoms.Scattering.Space3) ∂MeasureTheory.volume.restrict A, θ (T k) = θ k`
- `hp : 0 < ∫ (k : PhyslibColdAtoms.Scattering.Space3) in A, ‖θ k‖ ^ 2`
- `ht : 0 < t`
- `herr : (‖g - f‖ + L.settlingRate R D c k₁ k₂ * M / t) ^ 2 ≤ (∫ (k : PhyslibColdAtoms.Scattering.Space3) in A, ‖θ k‖ ^ 2) / 64`

### `PhyslibColdAtoms.Scattering.shellBeam_out_phase`

The scattering phase varies across the beam, but is identical on reflected modes.

```lean
theorem PhyslibColdAtoms.Scattering.shellBeam_out_phase (K : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.LongTail.ofShortRange
          (PhyslibColdAtoms.Scattering.hardSphere 1 ⋯)).outMomenta
      PhyslibColdAtoms.Scattering.shellBeam K =
    Complex.exp (-(2 * ↑‖K‖ * Complex.I)) * PhyslibColdAtoms.Scattering.shellBeam K
```

### `PhyslibColdAtoms.Scattering.transverse_clock`

A sufficient time in units with radius and kinetic coefficient one.
The input error is absolute in the normalisation of `shellBeam`.

```lean
theorem PhyslibColdAtoms.Scattering.transverse_clock {t : ℝ} (ht : 10000000000000 ≤ t)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 2000) :
  have x := PhyslibColdAtoms.Scattering.sphereMeasurement t g;
  (0 <
      PhyslibColdAtoms.Scattering.branchWeight
        (MeasureTheory.volume.restrict PhyslibColdAtoms.Scattering.transverseRegion) ↑↑x fun k =>
        ↑↑x (PhyslibColdAtoms.Scattering.swapTransverse k)) ∧
    2 <
      PhyslibColdAtoms.Scattering.selectedTrialS PhyslibColdAtoms.Scattering.transverseRegion
        PhyslibColdAtoms.Scattering.swapTransverse x
```

Hypotheses:

- `ht : 10000000000000 ≤ t`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 2000`
