# From tuned inequalities to the moving-pair experiment

Module `PhyslibColdAtoms.Scattering.TunedBell`, source [`PhyslibColdAtoms/Scattering/TunedBell.lean`](../../../PhyslibColdAtoms/Scattering/TunedBell.lean).

## Overview

Each choice of the four positive parameters gives weight estimates
for the same laboratory filters and a score estimate for the same
four pulse settings. For the second moment one may use either the
bound from the full scan or the one valid for all correlations.
The resulting test counts every incident pair, including rejections
and detector misses.

## Key results

* `StripDesign.Tuned.budget` applies the chosen coefficients to a
  single total momentum sector.
* `StripDesign.Tuned.scores` gives the two score bounds at a common fraction.
* `StripDesign.Tuned.run` gives joint admission, a CHSH excess and
  bounds on both testing errors for the mixed source.

## Hypotheses

One distinguishable pair per trial, unit masses and sphere radius,
ℏ = 1, a relative input within 10⁻⁹ in L² of the specified shell and
a setting-independent law in the allowed momentum box. The two
coherent filters and both calibrated pulses are fixed in advance.
Square pulses act on the full ladders without further interactions
or emission. Detection is independently 85% efficient. Select the
count and multiplier before sampling. Both hypotheses use independent
identically distributed trials with independent uniform settings.
The null is a local hidden-variable model.

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.budget`

The chosen parameters control the joint fraction, squared discrepancy
and one-sided weight for each allowed half total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.budget {D : PhyslibColdAtoms.Scattering.StripDesign}
  {J : D.Allowance} (E : D.Tuned J) {s : PhyslibColdAtoms.Scattering.Space3} (hs : D.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  D.selection.Budget s (PhyslibColdAtoms.Scattering.sphereMeasurement D.time g) E.fraction E.δ E.ρ
```

Hypotheses:

- `hs : D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.scores`

Joint admission and the two score inequalities for a tuned
geometry. They apply before choosing a statistical test.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.scores {D : PhyslibColdAtoms.Scattering.StripDesign}
  {J : D.Allowance} (E : D.Tuned J) (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000) :
  have Q := D.presetLaw ν p q hs hg;
  have u := D.selection.fraction (PhyslibColdAtoms.Scattering.sphereMeasurement D.time g) ν;
  E.fraction ≤ D.jointFraction ν (PhyslibColdAtoms.Scattering.sphereMeasurement D.time g) ∧
    2 + E.fraction * E.z ≤ Q.chsh ∧
      E.fraction ≤ u ∧
        2 + E.z * u ≤ Q.chsh ∧
          1 - 4 * (E.v + E.z / 8) * u ≤ PhyslibColdAtoms.Scattering.clickProduct (Q.cell true true)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.run`

Whenever the count condition holds, the same experiment achieves
the joint admission floor and CHSH excess and controls both errors
of the fixed-count product test.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.run {D : PhyslibColdAtoms.Scattering.StripDesign}
  {J : D.Allowance} (E : D.Tuned J) (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {n : ℕ}
  (hn : 1536 * E.v ≤ ↑n * E.fraction * E.z ^ 2) :
  have Q := D.presetLaw ν p q hs hg;
  E.fraction ≤ D.jointFraction ν (PhyslibColdAtoms.Scattering.sphereMeasurement D.time g) ∧
    2 + E.fraction * E.z ≤ Q.chsh ∧
      L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.productReject E.bet n)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
- `hn : 1536 * E.v ≤ ↑n * E.fraction * E.z ^ 2`
