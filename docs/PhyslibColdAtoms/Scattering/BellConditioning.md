# Conditioning on the number of disagreements

Module `PhyslibColdAtoms.Scattering.BellConditioning`, source [`PhyslibColdAtoms/Scattering/BellConditioning.lean`](../../../PhyslibColdAtoms/Scattering/BellConditioning.lean).

## Overview

With the conventional +1 score for a miss or a rejected input, a
disagreement changes the win indicator by exactly one in magnitude.
Write m for the number of disagreements among n incident pairs and
k for the number giving a positive change. The law of the two counts
is a binomial average over m followed by a binomial average over k.
The proof splits off one incident pair at a time and checks all three
values of the change. It retains the probability of m = 0, including
when the source never produces a disagreement.

## Key results

* `BellLaw.sum_change` and `BellLaw.count_bounds` recover the signed
  total and its support from the counts.
* `BellLaw.activity_eq_prob` and `BellLaw.signChance_eq_ratio` identify
  the two probabilities from the one-pair law.
* `BellLaw.activity_mul_sign` expresses the mean change in terms of
  the disagreement probability and the bias of its sign.
* `BellLaw.count_mean` gives the exact expectation of any statistic of
  the two counts.
* `BellLaw.count_event` gives the probability of any joint count event.
* `BellLaw.count_event_le` transfers a bound for each possible m to the
  whole fixed sample.

## Hypotheses

Use independent records with one law and independent uniform settings.
The number of incident pairs n is fixed in advance. The decomposition
applies to every admissible table under either hypothesis. It requires
no positive lower bound on the disagreement probability.

### `PhyslibColdAtoms.Scattering.BellLaw.activeCount`

Number of disagreements, including both signs, among all incident pairs.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.activeCount {n : ℕ}
  (r : Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot) : ℕ
```

Definition:

```lean
def activeCount {n : ℕ} (r : Fin n → Shot) : ℕ :=
  ∑ i, if change (r i) = 0 then 0 else 1
```

### `PhyslibColdAtoms.Scattering.BellLaw.plusCount`

Number of disagreements at the fourth setting pair, where the sign is positive.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.plusCount {n : ℕ}
  (r : Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot) : ℕ
```

Definition:

```lean
def plusCount {n : ℕ} (r : Fin n → Shot) : ℕ :=
  ∑ i, if change (r i) = 1 then 1 else 0
```

### `PhyslibColdAtoms.Scattering.BellLaw.activity`

Probability that the two scores disagree on one incident pair.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.activity (Q : PhyslibColdAtoms.Scattering.BellLaw) : ℝ
```

Definition:

```lean
def activity : ℝ := ∫ s, change s ^ 2 ∂Q.shot
```

### `PhyslibColdAtoms.Scattering.BellLaw.signChance`

Conditional probability of the positive sign among disagreements.
This is set to zero when a disagreement is impossible.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.signChance (Q : PhyslibColdAtoms.Scattering.BellLaw) : ℝ
```

Definition:

```lean
def signChance : ℝ := (Q.activity + (∫ s, change s ∂Q.shot)) / (2 * Q.activity)
```

### `PhyslibColdAtoms.Scattering.BellLaw.activity_mem`

The disagreement probability is in the closed unit interval.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.activity_mem (Q : PhyslibColdAtoms.Scattering.BellLaw) :
  Q.activity ∈ Set.Icc 0 1
```

### `PhyslibColdAtoms.Scattering.BellLaw.change_abs_le_activity`

The mean change has magnitude at most the disagreement probability,
including when that probability is zero.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.change_abs_le_activity
  (Q : PhyslibColdAtoms.Scattering.BellLaw) :
  |∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
        PhyslibColdAtoms.Scattering.BellLaw.change s ∂Q.shot| ≤
    Q.activity
```

### `PhyslibColdAtoms.Scattering.BellLaw.signChance_mem`

The probability of a positive sign is always in the closed unit interval.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.signChance_mem (Q : PhyslibColdAtoms.Scattering.BellLaw) :
  Q.signChance ∈ Set.Icc 0 1
```

### `PhyslibColdAtoms.Scattering.BellLaw.activity_mul_sign`

Multiplying the sign bias by the activity recovers the mean change.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.activity_mul_sign (Q : PhyslibColdAtoms.Scattering.BellLaw) :
  Q.activity * (2 * Q.signChance - 1) =
    ∫ (s : PhyslibColdAtoms.Scattering.BellLaw.Shot),
      PhyslibColdAtoms.Scattering.BellLaw.change s ∂Q.shot
```

### `PhyslibColdAtoms.Scattering.BellLaw.local_signChance_le`

A local law allows at most half of the disagreements to have positive sign.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.local_signChance_le (Q : PhyslibColdAtoms.Scattering.BellLaw)
  (h : Q.IsLocal) : Q.signChance ≤ 1 / 2
```

Hypotheses:

- `h : Q.IsLocal`

### `PhyslibColdAtoms.Scattering.BellLaw.count_mean`

Every function of the counts has an exact expectation under the full
fixed sample, even at zero or unit disagreement probability.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.count_mean (Q : PhyslibColdAtoms.Scattering.BellLaw) (n : ℕ)
  (g : ℕ → ℕ → ℝ) :
  ∫ (r : Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot),
      g (PhyslibColdAtoms.Scattering.BellLaw.activeCount r)
        (PhyslibColdAtoms.Scattering.BellLaw.plusCount r) ∂Q.trials n =
    PhyslibColdAtoms.Scattering.BellLaw.binMean n Q.activity fun m =>
      PhyslibColdAtoms.Scattering.BellLaw.binMean m Q.signChance (g m)
```

### `PhyslibColdAtoms.Scattering.BellLaw.count_event`

The exact probability of a joint count event. The outer average
includes the probability of a sample without any disagreement.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.count_event (Q : PhyslibColdAtoms.Scattering.BellLaw) (n : ℕ)
  (A : Set (ℕ × ℕ)) :
  (Q.trials n).real
      {r |
        (PhyslibColdAtoms.Scattering.BellLaw.activeCount r,
            PhyslibColdAtoms.Scattering.BellLaw.plusCount r) ∈
          A} =
    PhyslibColdAtoms.Scattering.BellLaw.binMean n Q.activity fun m =>
      PhyslibColdAtoms.Scattering.BellLaw.binMean m Q.signChance fun k => A.indicator 1 (m, k)
```

### `PhyslibColdAtoms.Scattering.BellLaw.count_event_le`

A bound for each possible disagreement count gives a bound on the
unconditional event by averaging over all disagreement counts.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.count_event_le (Q : PhyslibColdAtoms.Scattering.BellLaw) (n : ℕ)
  (A : Set (ℕ × ℕ)) {f : ℕ → ℝ}
  (h :
    ∀ m ≤ n,
      (PhyslibColdAtoms.Scattering.BellLaw.binMean m Q.signChance fun k => A.indicator 1 (m, k)) ≤
        f m) :
  (Q.trials n).real
      {r |
        (PhyslibColdAtoms.Scattering.BellLaw.activeCount r,
            PhyslibColdAtoms.Scattering.BellLaw.plusCount r) ∈
          A} ≤
    PhyslibColdAtoms.Scattering.BellLaw.binMean n Q.activity f
```

Hypotheses:

- `h : ∀ m ≤ n, (PhyslibColdAtoms.Scattering.BellLaw.binMean m Q.signChance fun k => A.indicator 1 (m, k)) ≤ f m`

### `PhyslibColdAtoms.Scattering.BellLaw.count_event_le_const`

A uniform bound for all disagreement counts needs no estimate of
the disagreement probability.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.count_event_le_const (Q : PhyslibColdAtoms.Scattering.BellLaw)
  (n : ℕ) (A : Set (ℕ × ℕ)) {c : ℝ}
  (h :
    ∀ m ≤ n,
      (PhyslibColdAtoms.Scattering.BellLaw.binMean m Q.signChance fun k => A.indicator 1 (m, k)) ≤
        c) :
  (Q.trials n).real
      {r |
        (PhyslibColdAtoms.Scattering.BellLaw.activeCount r,
            PhyslibColdAtoms.Scattering.BellLaw.plusCount r) ∈
          A} ≤
    c
```

Hypotheses:

- `h : ∀ m ≤ n, (PhyslibColdAtoms.Scattering.BellLaw.binMean m Q.signChance fun k => A.indicator 1 (m, k)) ≤ c`

### `PhyslibColdAtoms.Scattering.BellLaw.sum_change`

The signed total computed from the records is twice the number of
positive changes minus the number of disagreements.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.sum_change {n : ℕ}
  (r : Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot) :
  ∑ i, PhyslibColdAtoms.Scattering.BellLaw.change (r i) =
    2 * ↑(PhyslibColdAtoms.Scattering.BellLaw.plusCount r) -
      ↑(PhyslibColdAtoms.Scattering.BellLaw.activeCount r)
```

### `PhyslibColdAtoms.Scattering.BellLaw.count_bounds`

The counts always lie in the support of the two binomial laws.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.count_bounds {n : ℕ}
  (r : Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot) :
  PhyslibColdAtoms.Scattering.BellLaw.plusCount r ≤
      PhyslibColdAtoms.Scattering.BellLaw.activeCount r ∧
    PhyslibColdAtoms.Scattering.BellLaw.activeCount r ≤ n
```

### `PhyslibColdAtoms.Scattering.BellLaw.activity_eq_prob`

Activity is exactly the probability of a nonzero change.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.activity_eq_prob (Q : PhyslibColdAtoms.Scattering.BellLaw) :
  Q.activity = Q.shot.real {s | PhyslibColdAtoms.Scattering.BellLaw.change s ≠ 0}
```

### `PhyslibColdAtoms.Scattering.BellLaw.positive_change_prob`

The probability of a positive change factors into the probability
of a disagreement and its conditional probability of positive sign.
The identity still holds when disagreements are impossible.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.positive_change_prob (Q : PhyslibColdAtoms.Scattering.BellLaw) :
  Q.shot.real {s | PhyslibColdAtoms.Scattering.BellLaw.change s = 1} = Q.activity * Q.signChance
```

### `PhyslibColdAtoms.Scattering.BellLaw.signChance_eq_ratio`

The sign probability is the ordinary conditional frequency ratio,
using Lean's zero value for division by zero.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.signChance_eq_ratio (Q : PhyslibColdAtoms.Scattering.BellLaw) :
  Q.signChance =
    Q.shot.real {s | PhyslibColdAtoms.Scattering.BellLaw.change s = 1} /
      Q.shot.real {s | PhyslibColdAtoms.Scattering.BellLaw.change s ≠ 0}
```
