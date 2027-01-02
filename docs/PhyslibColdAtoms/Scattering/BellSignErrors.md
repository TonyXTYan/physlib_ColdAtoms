# Finite-sample error control for the sign test

Module `PhyslibColdAtoms.Scattering.BellSignErrors`, source [`PhyslibColdAtoms/Scattering/BellSignErrors.lean`](../../../PhyslibColdAtoms/Scattering/BellSignErrors.lean).

## Overview

Under a local law, a disagreement favours the positive sign with
probability at most one half. Conditional on any number of disagreements
we can therefore compare with fair signs. Under an alternative, reflect
the sign count and compare with an upper tail. At least 6400 disagreements
allow a sharper estimate than Hoeffding's inequality. For moderate
expected counts allow 0.001 for too few disagreements. From a mean of
12000 onwards average a quadratic upper bound over the count.

## Key results

* `BellLaw.sign_false_alarm` controls the rejection probability under
  every local law for every fixed trial count.
* `BellLaw.sign_miss` controls the miss probability from lower bounds
  on the expected signed total and the bias among disagreements.

## Hypotheses

Use the entire prespecified run of independent, identically distributed
trials with independent fair settings. The alternative must meet the
two quantitative count conditions. No positive disagreement rate is
required under the null.

### `PhyslibColdAtoms.Scattering.BellLaw.sign_false_alarm`

Every local null has at most 5% false alarms. This applies even to
a source with no disagreements, and does not require a minimum run.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.sign_false_alarm (L : PhyslibColdAtoms.Scattering.BellLaw)
  (hl : L.IsLocal) (n : ℕ) :
  (L.trials n).real (PhyslibColdAtoms.Scattering.BellLaw.signReject n) ≤ 1 / 20
```

Hypotheses:

- `hl : L.IsLocal`

### `PhyslibColdAtoms.Scattering.BellLaw.sign_miss`

A positive expected total of at least 420, together with bias
squared times expected disagreements at least 3.325², makes the miss
probability at most 5%. Both conditions concern population means.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.sign_miss (Q : PhyslibColdAtoms.Scattering.BellLaw) {n : ℕ}
  (hy : 420 ≤ (2 * Q.signChance - 1) * (↑n * Q.activity))
  (hs : 3.325 ^ 2 ≤ (2 * Q.signChance - 1) ^ 2 * (↑n * Q.activity)) :
  (Q.trials n).real (PhyslibColdAtoms.Scattering.BellLaw.signReject n)ᶜ ≤ 1 / 20
```

Hypotheses:

- `hy : 420 ≤ (2 * Q.signChance - 1) * (↑n * Q.activity)`
- `hs : 3.325 ^ 2 ≤ (2 * Q.signChance - 1) ^ 2 * (↑n * Q.activity)`
