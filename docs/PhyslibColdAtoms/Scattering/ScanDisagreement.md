# Disagreement at the fourth setting pair

Module `PhyslibColdAtoms.Scattering.ScanDisagreement`, source [`PhyslibColdAtoms/Scattering/ScanDisagreement.lean`](../../../PhyslibColdAtoms/Scattering/ScanDisagreement.lean).

## Overview

The fourth setting pair has phases π/2 and 5π/4. Its correlation
controls the second moment of the change in the win indicator. The
real part of the interference coefficient nearly saturates its
norm bound with negative sign. This also limits its imaginary part.
Projecting onto the direction (−15,1) gives one linear estimate that
works for both the central and the 901-strip budgets.

## Key results

* `ladderScore_fourth` bounds the correlation after independent loss
  in terms of incident weight and squared amplitude difference.
* `KickSelection.boost_fourth` includes one-sided and rejected trials.
* `KickSelection.mixed_fourth` passes the result to a source mixture.

## Hypotheses

The scan holds drive and phase error fixed on each arm. Only detection
on rung one scores negatively. The detector efficiencies are 85%.
The two stations cannot choose the phases separately for each value
of the unobserved total momentum.

### `PhyslibColdAtoms.Scattering.ladderScore_fourth`

A lower bound on the raw fourth correlation. It remains valid
on unbalanced ladders and at zero input weight.

```lean
theorem PhyslibColdAtoms.Scattering.ladderScore_fourth
  (p q : PhyslibQuantumMechanics.Bragg.CertifiedPulse 0) (u w : ℂ) :
  -0.516 * (‖u‖ ^ 2 + ‖w‖ ^ 2) - 17 * ‖u - w‖ ^ 2 ≤
    PhyslibColdAtoms.Scattering.ladderScore (p.scan (Real.pi / 2)) (q.scan (5 * Real.pi / 4)) u w
```

### `PhyslibColdAtoms.Scattering.KickSelection.boost_fourth`

One-sided admissions have a smaller disagreement rate than the
worst-case joint bound. The same coefficient therefore applies on
the entire union of the filters.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_fourth
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) {s : PhyslibColdAtoms.Scattering.Space3}
  {f «δ» ρ r : ℝ} (ho : S.Overlap s) (H : S.Budget s x f «δ» ρ) (hr : 1.516 + 17 * «δ» ≤ r)
  (hu : 0.867 ≤ r) :
  1 - r * (S.seen s x / ‖x‖ ^ 2) ≤
    PhyslibColdAtoms.Scattering.clickProduct
      (S.boostTable s x (p.scan (Real.pi / 2)) (q.scan (5 * Real.pi / 4)))
```

Hypotheses:

- `ho : S.Overlap s`
- `H : S.Budget s x f «δ» ρ`
- `hr : 1.516 + 17 * «δ» ≤ r`
- `hu : 0.867 ≤ r`

### `PhyslibColdAtoms.Scattering.KickSelection.rest_fourth`

At rest the fourth correlation uses the stationary detector law.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.rest_fourth
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) {f «δ» ρ r : ℝ} (ho : S.Overlap 0)
  (H : S.Budget 0 x f «δ» ρ) (hr : 1.516 + 17 * «δ» ≤ r) (hu : 0.867 ≤ r) :
  1 - r * (PhyslibColdAtoms.Scattering.pairedWeight S.labels x / ‖x‖ ^ 2) ≤
    PhyslibColdAtoms.Scattering.clickProduct
      (S.table (p.scan (Real.pi / 2)) (q.scan (5 * Real.pi / 4)) x)
```

Hypotheses:

- `ho : S.Overlap 0`
- `H : S.Budget 0 x f «δ» ρ`
- `hr : 1.516 + 17 * «δ» ≤ r`
- `hu : 0.867 ≤ r`

### `PhyslibColdAtoms.Scattering.KickSelection.mixed_fourth`

At the fourth setting pair, the fraction of pairs with different
recorded signs is bounded by r/2 times the probability of admission
at either station, including the random choice of total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.mixed_fourth
  (S : PhyslibColdAtoms.Scattering.KickSelection) (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) {f «δ» ρ r : ℝ}
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s)
  (H : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Budget s x f «δ» ρ)
  (hr : 1.516 + 17 * «δ» ≤ r) (hu : 0.867 ≤ r) :
  1 - r * S.fraction x ν ≤
    PhyslibColdAtoms.Scattering.clickProduct
      (S.mixedTable x (p.scan (Real.pi / 2)) (q.scan (5 * Real.pi / 4)) ν)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `H : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Budget s x f «δ» ρ`
- `hr : 1.516 + 17 * «δ» ≤ r`
- `hu : 0.867 ≤ r`
