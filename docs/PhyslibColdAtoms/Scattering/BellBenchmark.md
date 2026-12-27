# Equal-cost benchmark for decisions based on two counts

Module `PhyslibColdAtoms.Scattering.BellBenchmark`, source [`PhyslibColdAtoms/Scattering/BellBenchmark.lean`](../../../PhyslibColdAtoms/Scattering/BellBenchmark.lean).

## Overview

Compare two abstract count laws. Under both, the number M of
disagreements is binomial with n trials and probability p. Conditional
on M, the number K of positive signs has probability 1/2 under the
null and (1 + d)/2 under the alternative. A decision specifies a
rejection probability for every attainable pair (M, K).

At each pair the smaller of the two masses is the least contribution
to the sum of the false-alarm and miss probabilities. Rejecting when
the likelihood ratio is at least one attains that sum. Either action
on a tie costs the same, including a sample with no disagreements.
An extra draw cannot raise the minimum sum.

## Key results

* `BellLaw.countRisk_likelihoodCut` gives the exact sum for the
  likelihood-ratio decision.
* `BellLaw.minimumCountRisk_le` bounds every randomised count decision.
* `BellLaw.minimumCountRisk_antitone` compares fixed run lengths.
* `BellLaw.minimumCountRisk_excludes` turns a strict lower bound on the
  sum into an obstruction to simultaneous error control.

## Hypotheses

Use fixed sample sizes, common disagreement probability p in [0, 1]
and alternative sign bias d in [0, 1]. Several identities hold
algebraically for arbitrary real parameters. The comparison concerns
only decisions based on (M, K) for this pair of abstract distributions.
It gives no claim of physical realisability or optimality for other
data. Minimising the sum need not balance the two errors.

### `PhyslibColdAtoms.Scattering.BellLaw.countLikelihood`

Likelihood ratio of the two count laws on their common null support.
This expression also covers d = 1, with the usual convention 0⁰ = 1.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.countLikelihood (d : ℝ) (m k : ℕ) : ℝ
```

Definition:

```lean
def countLikelihood (d : ℝ) (m k : ℕ) : ℝ := (1 + d) ^ k * (1 - d) ^ (m - k)
```

### `PhyslibColdAtoms.Scattering.BellLaw.likelihoodCut`

Reject when the alternative mass is at least the null mass.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.likelihoodCut (d : ℝ) (m k : ℕ) : ℝ
```

Definition:

```lean
def likelihoodCut (d : ℝ) (m k : ℕ) : ℝ := if 1 ≤ countLikelihood d m k then 1 else 0
```

### `PhyslibColdAtoms.Scattering.BellLaw.countRisk`

Sum of the false-alarm and miss probabilities when g m k is the
chance of rejecting at the observed counts.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.countRisk (n : ℕ) (p d : ℝ) (g : ℕ → ℕ → ℝ) : ℝ
```

Definition:

```lean
def countRisk (n : ℕ) (p d : ℝ) (g : ℕ → ℕ → ℝ) : ℝ :=
  binMean n p (fun m => binMean m (1 / 2) (g m)) +
    binMean n p (fun m => binMean m ((1 + d) / 2) (fun k => 1 - g m k))
```

### `PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk`

Sum of the smaller masses at every possible count pair.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk (n : ℕ) (p d : ℝ) : ℝ
```

Definition:

```lean
def minimumCountRisk (n : ℕ) (p d : ℝ) : ℝ :=
  binMean n p (fun m => binMean m (1 / 2) (fun k => min 1 (countLikelihood d m k)))
```

### `PhyslibColdAtoms.Scattering.BellLaw.likelihoodCut_mem`

The likelihood rule is an admissible deterministic decision at every pair.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.likelihoodCut_mem (d : ℝ) (m k : ℕ) :
  PhyslibColdAtoms.Scattering.BellLaw.likelihoodCut d m k ∈ Set.Icc 0 1
```

### `PhyslibColdAtoms.Scattering.BellLaw.countLikelihood_mass`

Multiplication by the sign likelihood ratio gives the alternative
mass. The common probability of M is unchanged.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.countLikelihood_mass (d : ℝ) (m k : ℕ) :
  PhyslibColdAtoms.Scattering.BellLaw.binMass m ((1 + d) / 2) k =
    PhyslibColdAtoms.Scattering.BellLaw.binMass m (1 / 2) k *
      PhyslibColdAtoms.Scattering.BellLaw.countLikelihood d m k
```

### `PhyslibColdAtoms.Scattering.BellLaw.countRisk_likelihoodCut`

The likelihood cut attains the sum of the pointwise smaller masses.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.countRisk_likelihoodCut (n : ℕ) (p d : ℝ) :
  PhyslibColdAtoms.Scattering.BellLaw.countRisk n p d
      (PhyslibColdAtoms.Scattering.BellLaw.likelihoodCut d) =
    PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk n p d
```

### `PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk_le`

Any decision using only the counts, including a randomised one,
has error sum at least that of the likelihood cut.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk_le {n : ℕ} {p d : ℝ} {g : ℕ → ℕ → ℝ}
  (hp : p ∈ Set.Icc 0 1) (hg : ∀ m ≤ n, ∀ k ≤ m, g m k ∈ Set.Icc 0 1) :
  PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk n p d ≤
    PhyslibColdAtoms.Scattering.BellLaw.countRisk n p d g
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`
- `hg : ∀ m ≤ n, ∀ k ≤ m, g m k ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk_antitone`

With p and d fixed, the minimum possible sum of the two errors
is nonincreasing in the number of incident pairs.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk_antitone {p : ℝ} (hp : p ∈ Set.Icc 0 1)
  (d : ℝ) : Antitone fun n => PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk n p d
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`

### `PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk_excludes`

If the minimum error sum at N exceeds twice the target, then for
any n ≤ N at least one error strictly exceeds the target.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk_excludes {n N : ℕ} {p d α : ℝ} {g : ℕ → ℕ → ℝ}
  (hp : p ∈ Set.Icc 0 1) (hn : n ≤ N)
  (hb : 2 * α < PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk N p d)
  (hg : ∀ m ≤ n, ∀ k ≤ m, g m k ∈ Set.Icc 0 1) :
  (α <
      PhyslibColdAtoms.Scattering.BellLaw.binMean n p fun m =>
        PhyslibColdAtoms.Scattering.BellLaw.binMean m (1 / 2) (g m)) ∨
    α <
      PhyslibColdAtoms.Scattering.BellLaw.binMean n p fun m =>
        PhyslibColdAtoms.Scattering.BellLaw.binMean m ((1 + d) / 2) fun k => 1 - g m k
```

Hypotheses:

- `hp : p ∈ Set.Icc 0 1`
- `hn : n ≤ N`
- `hb : 2 * α < PhyslibColdAtoms.Scattering.BellLaw.minimumCountRisk N p d`
- `hg : ∀ m ≤ n, ∀ k ≤ m, g m k ∈ Set.Icc 0 1`
