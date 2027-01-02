# A common sign test for the strip designs

Module `PhyslibColdAtoms.Scattering.SignDesign`, source [`PhyslibColdAtoms/Scattering/SignDesign.lean`](../../../PhyslibColdAtoms/Scattering/SignDesign.lean).

## Overview

The geometry supplies three numbers. The joint admission floor f,
excess coefficient z and disagreement coefficient v enter the two
inequalities in the sign-test budget. The same two counts determine
the decision for all designs. No fitted probability or multiplier
enters the data analysis.

## Key results

* `StripDesign.Tuned.sign_run` gives the joint admission, excess and
  error bounds for tuned estimates with any proved flight allowance.
* `StripDesign.MeetsSignBudget` covers the long, short and two tuned
  estimates of the score and the fourth correlation.
* `StripDesign.sign_test` applies the same fixed-count test in all
  four cases.

## Hypotheses

Use one distinguishable pair per trial, unit masses and sphere radius,
ℏ = 1, the specified correlated relative input within 10⁻⁹ in L² of
the shell and a setting-independent source in the allowed box. The
fixed coherent filters and two calibrated square pulses act on the
full ladders without further interactions or emission. Each detector
has independent efficiency 85%. Misses and rejections score +1. Choose
one design and count in advance. Use independent identically distributed
pairs with independent uniform settings and a local hidden-variable null.

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.sign_run`

Use the sign test with any tuned allowance. The CHSH bound uses
the same joint fraction as the corresponding product-test estimate.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.sign_run {D : PhyslibColdAtoms.Scattering.StripDesign}
  {J : D.Allowance} (E : D.Tuned J) (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {n : ℕ}
  (hn : PhyslibColdAtoms.Scattering.BellLaw.SignBudget n E.fraction E.z E.v) :
  have Q := D.presetLaw ν p q hs hg;
  E.fraction ≤ D.jointFraction ν (PhyslibColdAtoms.Scattering.sphereMeasurement D.time g) ∧
    2 + E.fraction * E.z ≤ Q.chsh ∧
      L.ControlsErrors Q (PhyslibColdAtoms.Scattering.BellLaw.signReject n)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
- `hn : PhyslibColdAtoms.Scattering.BellLaw.SignBudget n E.fraction E.z E.v`

### `PhyslibColdAtoms.Scattering.StripDesign.MeetsSignBudget`

The sign-test count condition for any of four estimates. The
first tuned case uses the default inverse-cubic squared flight error
and the last uses the sharper inverse seventh power.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.MeetsSignBudget
  (D : PhyslibColdAtoms.Scattering.StripDesign) (n : ℕ) : Prop
```

Definition:

```lean
def MeetsSignBudget (D : StripDesign) (n : ℕ) : Prop :=
  (D.Eligible ∧ SignBudget n D.admission (margin D.width) (moment D.width)) ∨
  (D.Ready ∧ SignBudget n D.shortFloor D.shortMargin 0.371) ∨
  (∃ E : Tuned D, SignBudget n E.fraction E.z E.v) ∨
  (∃ E : Tuned D D.rapid, SignBudget n E.fraction E.z E.v)
```

### `PhyslibColdAtoms.Scattering.StripDesign.sign_test`

Any of the four analytic estimates suffices for a 5% bound on
each error with the same decision rule on the original records.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.sign_test (D : PhyslibColdAtoms.Scattering.StripDesign)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν] (p q : PhyslibColdAtoms.Scattering.KickSetting 0)
  (hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s)
  {g : PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000)
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) {n : ℕ} (hn : D.MeetsSignBudget n) :
  L.ControlsErrors (D.presetLaw ν p q hs hg) (PhyslibColdAtoms.Scattering.BellLaw.signReject n)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `hs : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, D.Allowed s`
- `hg : ‖g - PhyslibColdAtoms.Scattering.shellInput‖ ≤ 1 / 1000000000`
- `hl : L.IsLocal`
- `hn : D.MeetsSignBudget n`
