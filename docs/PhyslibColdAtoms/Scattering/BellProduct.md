# Evidence from rare disagreements in a Bell test

Module `PhyslibColdAtoms.Scattering.BellProduct`, source [`PhyslibColdAtoms/Scattering/BellProduct.lean`](../../../PhyslibColdAtoms/Scattering/BellProduct.lean).

## Overview

Two missed detections win at the first three setting pairs and lose at
the fourth. Subtract this known win indicator on each recorded trial.
The resulting change X is zero when the two scores agree, including on
all double misses. Otherwise X is +1 at the fourth setting pair and −1
at the other three.

Multiply the factors 1 + b X on all trials. Under the local null the
mean factor is at most one. For an alternative with mean change at least
2 b f and second moment at most f, the reciprocal factor has mean at most
1 − b² f. Independence makes both expectations factor over the records.
Applying Markov's inequality in the two directions controls both errors.

## Key results

* `BellLaw.product_false_alarm` bounds the chance of a final product
  of at least 20 under the local null by 5%.
* `BellLaw.product_miss` bounds the probability of falling short of 20
  under the alternative by 20 exp(−n b² f).
* `BellLaw.product_miss_le_twentieth` gives a trial budget using only
  the signed CHSH value and the double-miss probabilities.

## Hypotheses

The trial count and 0 < b < 1 are fixed before observing data. Records
are independent with one common law and uniform independent settings.
The frequency bound f is used only to guarantee power against the
alternative. No knowledge of the admission rate is required under the
local null. A fixed sample includes every incident pair.

### `PhyslibColdAtoms.Scattering.BellLaw.evidence`

Multiply one positive factor per trial when 0 < b < 1.
If the two local scores agree the factor is one.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.evidence (b : ℝ) {n : ℕ}
  (r : Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot) : ℝ
```

Definition:

```lean
def evidence (b : ℝ) {n : ℕ} (r : Fin n → Shot) : ℝ :=
  ∏ i, (1 + b * change (r i))
```

### `PhyslibColdAtoms.Scattering.BellLaw.productReject`

The rejection region of the fixed-count test at a 5% false-alarm level.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.productReject (b : ℝ) (n : ℕ) :
  Set (Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot)
```

Definition:

```lean
def productReject (b : ℝ) (n : ℕ) : Set (Fin n → Shot) := {r | 20 ≤ evidence b r}
```

### `PhyslibColdAtoms.Scattering.BellLaw.evidence_pos`

The statistic remains positive for every possible sample.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.evidence_pos {b : ℝ} {n : ℕ} (hb : 0 < b) (hu : b < 1)
  (r : Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot) :
  0 < PhyslibColdAtoms.Scattering.BellLaw.evidence b r
```

Hypotheses:

- `hb : 0 < b`
- `hu : b < 1`

### `PhyslibColdAtoms.Scattering.BellLaw.product_false_alarm`

Local models give a nonpositive mean change, so the product reaches
20 at the end of the fixed sample with probability at most 5%.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.product_false_alarm {b : ℝ}
  (Q : PhyslibColdAtoms.Scattering.BellLaw) (hb : 0 < b) (hu : b < 1) (h : Q.IsLocal) (n : ℕ) :
  (Q.trials n).real (PhyslibColdAtoms.Scattering.BellLaw.productReject b n) ≤ 1 / 20
```

Hypotheses:

- `hb : 0 < b`
- `hu : b < 1`
- `h : Q.IsLocal`

### `PhyslibColdAtoms.Scattering.BellLaw.reciprocal_mean_le`

A lower bound on the mean and an upper bound on the second moment
control the reciprocal even when the nonzero observations are rare.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.reciprocal_mean_le {b f : ℝ}
  (Q : PhyslibColdAtoms.Scattering.BellLaw) (hb : 0 < b) (hu : b < 1)
  (hm :
    2 * b * f ≤
      ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
        PhyslibColdAtoms.Scattering.BellLaw.change s ∂Q.shot)
  (hv :
    ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
        PhyslibColdAtoms.Scattering.BellLaw.change s ^ 2 ∂Q.shot ≤
      f) :
  ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
      (1 + b * PhyslibColdAtoms.Scattering.BellLaw.change s)⁻¹ ∂Q.shot ≤
    1 - b ^ 2 * f
```

Hypotheses:

- `hb : 0 < b`
- `hu : b < 1`
- `hm : 2 * b * f ≤ ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot), PhyslibColdAtoms.Scattering.BellLaw.change s ∂Q.shot`
- `hv : ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot), PhyslibColdAtoms.Scattering.BellLaw.change s ^ 2 ∂Q.shot ≤ f`

### `PhyslibColdAtoms.Scattering.BellLaw.product_miss`

Under the alternative the chance that the product falls short of 20
is at most 20 exp(−n b² f). The count scales inversely with f at fixed b.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.product_miss {b f : ℝ} (Q : PhyslibColdAtoms.Scattering.BellLaw)
  (hb : 0 < b) (hu : b < 1)
  (hm :
    2 * b * f ≤
      ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
        PhyslibColdAtoms.Scattering.BellLaw.change s ∂Q.shot)
  (hv :
    ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
        PhyslibColdAtoms.Scattering.BellLaw.change s ^ 2 ∂Q.shot ≤
      f)
  (n : ℕ) :
  (Q.trials n).real (PhyslibColdAtoms.Scattering.BellLaw.productReject b n)ᶜ ≤
    20 * Real.exp (-↑n * b ^ 2 * f)
```

Hypotheses:

- `hb : 0 < b`
- `hu : b < 1`
- `hm : 2 * b * f ≤ ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot), PhyslibColdAtoms.Scattering.BellLaw.change s ∂Q.shot`
- `hv : ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot), PhyslibColdAtoms.Scattering.BellLaw.change s ^ 2 ∂Q.shot ≤ f`

### `PhyslibColdAtoms.Scattering.BellLaw.product_power`

Six units of exponential decay control the missed-detection probability
at 5%. A bound on the second moment can be supplied directly.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.product_power {b f : ℝ} {n : ℕ}
  (Q : PhyslibColdAtoms.Scattering.BellLaw) (hb : 0 < b) (hu : b < 1) (hs : 2 + 16 * b * f ≤ Q.chsh)
  (hv :
    ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
        PhyslibColdAtoms.Scattering.BellLaw.change s ^ 2 ∂Q.shot ≤
      f)
  (hn : 6 ≤ ↑n * b ^ 2 * f) :
  (Q.trials n).real (PhyslibColdAtoms.Scattering.BellLaw.productReject b n)ᶜ ≤ 1 / 20
```

Hypotheses:

- `hb : 0 < b`
- `hu : b < 1`
- `hs : 2 + 16 * b * f ≤ Q.chsh`
- `hv : ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot), PhyslibColdAtoms.Scattering.BellLaw.change s ^ 2 ∂Q.shot ≤ f`
- `hn : 6 ≤ ↑n * b ^ 2 * f`

### `PhyslibColdAtoms.Scattering.BellLaw.product_miss_le_twentieth`

An excess of at least 16 b f and a double-miss probability of at least
1 − f at every setting suffice for a missed-detection probability of at most
5% once n b² f reaches six. The unknown f need not be supplied to the test.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.product_miss_le_twentieth {b f : ℝ} {n : ℕ}
  (Q : PhyslibColdAtoms.Scattering.BellLaw) (hb : 0 < b) (hu : b < 1) (hs : 2 + 16 * b * f ≤ Q.chsh)
  (hd : ∀ (a b : Bool), 1 - f ≤ Q.cell a b none none) (hn : 6 ≤ ↑n * b ^ 2 * f) :
  (Q.trials n).real (PhyslibColdAtoms.Scattering.BellLaw.productReject b n)ᶜ ≤ 1 / 20
```

Hypotheses:

- `hb : 0 < b`
- `hu : b < 1`
- `hs : 2 + 16 * b * f ≤ Q.chsh`
- `hd : ∀ (a b : Bool), 1 - f ≤ Q.cell a b none none`
- `hn : 6 ≤ ↑n * b ^ 2 * f`
