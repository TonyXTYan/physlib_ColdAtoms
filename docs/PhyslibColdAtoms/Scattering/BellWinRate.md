# A fixed trial count for a CHSH win-rate test

Module `PhyslibColdAtoms.Scattering.BellWinRate`, source [`PhyslibColdAtoms/Scattering/BellWinRate.lean`](../../../PhyslibColdAtoms/Scattering/BellWinRate.lean).

## Overview

Choose the number of independent trials before sampling. For a proposed
CHSH excess δ above two, reject the local null when the fraction of wins
reaches 3/4 + δ/16. The threshold sits halfway between the local ceiling
and the alternative's guaranteed win probability. Hoeffding's inequality
gives the same upper bound exp(−n δ² / 128) on the two error probabilities.

## Key results

* `BellLaw.rate_false_alarm` bounds the chance of rejecting a local model.
* `BellLaw.rate_miss` bounds the chance of missing the alternative.
* `BellLaw.rate_errors_le_twentieth` gives a sufficient trial count
  for both errors to be at most 5%.

## Hypotheses

Each record has the same law, including the four equally likely settings
and every detection outcome. Records are independent. The count is fixed
before observing the sample. The trial count is sufficient and may be
very conservative. It gives no elapsed time without a source rate.

### `PhyslibColdAtoms.Scattering.BellLaw.winRate`

The empirical win probability for a record of predetermined length.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.winRate {n : ℕ}
  (r : Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot) : ℝ
```

Definition:

```lean
def winRate {n : ℕ} (r : Fin n → Shot) : ℝ := (∑ i, win (r i)) / n
```

### `PhyslibColdAtoms.Scattering.BellLaw.rateReject`

Reject when the empirical win rate is at least halfway from the local
ceiling to the guaranteed alternative win probability.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.rateReject («δ» : ℝ) (n : ℕ) :
  Set (Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot)
```

Definition:

```lean
def rateReject (δ : ℝ) (n : ℕ) : Set (Fin n → Shot) :=
  {r | 3/4 + δ/16 ≤ winRate r}
```

### `PhyslibColdAtoms.Scattering.BellLaw.rate_false_alarm`

A local hidden-variable law has probability at most exp(−n δ² / 128)
of rejection at the stated fixed threshold.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.rate_false_alarm (Q : PhyslibColdAtoms.Scattering.BellLaw)
  {n : ℕ} {«δ» : ℝ} (hn : 0 < n) (hδ : 0 < «δ») (h : Q.IsLocal) :
  (Q.trials n).real (PhyslibColdAtoms.Scattering.BellLaw.rateReject «δ» n) ≤
    Real.exp (-↑n * «δ» ^ 2 / 128)
```

Hypotheses:

- `hn : 0 < n`
- `hδ : 0 < «δ»`
- `h : Q.IsLocal`

### `PhyslibColdAtoms.Scattering.BellLaw.rate_miss`

Under a CHSH excess of at least δ, the chance that the win rate
falls below the threshold is at most exp(−n δ² / 128).

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.rate_miss (Q : PhyslibColdAtoms.Scattering.BellLaw) {n : ℕ}
  {«δ» : ℝ} (hn : 0 < n) (hδ : 0 < «δ») (hs : 2 + «δ» ≤ Q.chsh) :
  (Q.trials n).real (PhyslibColdAtoms.Scattering.BellLaw.rateReject «δ» n)ᶜ ≤
    Real.exp (-↑n * «δ» ^ 2 / 128)
```

Hypotheses:

- `hn : 0 < n`
- `hδ : 0 < «δ»`
- `hs : 2 + «δ» ≤ Q.chsh`

### `PhyslibColdAtoms.Scattering.BellLaw.exp_neg_three`

Three units of exponential decay suffice for an error probability below 5%.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.exp_neg_three : Real.exp (-3) < 1 / 20
```

### `PhyslibColdAtoms.Scattering.BellLaw.rate_errors_le_twentieth`

For one common test, n δ² ≥ 384 suffices to control both errors at 5%.
The first probability is under a local law and the second is under the alternative.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.rate_errors_le_twentieth
  (Q : PhyslibColdAtoms.Scattering.BellLaw) {n : ℕ} {«δ» : ℝ}
  (L : PhyslibColdAtoms.Scattering.BellLaw) (hl : L.IsLocal) (hδ : 0 < «δ») (hs : 2 + «δ» ≤ Q.chsh)
  (hn : 384 ≤ ↑n * «δ» ^ 2) :
  (L.trials n).real (PhyslibColdAtoms.Scattering.BellLaw.rateReject «δ» n) ≤ 1 / 20 ∧
    (Q.trials n).real (PhyslibColdAtoms.Scattering.BellLaw.rateReject «δ» n)ᶜ ≤ 1 / 20
```

Hypotheses:

- `hl : L.IsLocal`
- `hδ : 0 < «δ»`
- `hs : 2 + «δ» ≤ Q.chsh`
- `hn : 384 ≤ ↑n * «δ» ^ 2`
