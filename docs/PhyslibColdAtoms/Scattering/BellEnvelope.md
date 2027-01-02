# A quadratic bound for conditional sign errors

Module `PhyslibColdAtoms.Scattering.BellEnvelope`, source [`PhyslibColdAtoms/Scattering/BellEnvelope.lean`](../../../PhyslibColdAtoms/Scattering/BellEnvelope.lean).

## Overview

Let x be the expected number of disagreements and t = (M − x)/x.
When M is at least 95% of x, compare the conditional miss probability
with a binomial upper tail at a cut-off that depends on t. Cap the
cut-off at its value for t = 0.05. The resulting tail estimate lies
below a single quadratic in t. Its linear term will average to zero,
retaining the benefit of runs with more disagreements than expected.

## Key results

* `BellLaw.sign_gap` supplies the cut-off from the signed bias.
* `BellLaw.sign_envelope` bounds the exponential times the rational
  tail factor by the quadratic.

## Hypotheses

The expected count x is positive, the relative deviation is at least
−0.05 and the bias d satisfies d² x ≥ 3.325² and d ≥ 0. These algebraic
estimates do not assume a normal approximation.

### `PhyslibColdAtoms.Scattering.BellLaw.missCut`

Centred threshold used to bound the chance of a missed signal.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.missCut (t : ℝ) : ℝ
```

Definition:

```lean
def missCut (t : ℝ) : ℝ := 1.6618 + 1.6625 * min 0.05 t
```

### `PhyslibColdAtoms.Scattering.BellLaw.missCut_mem`

Range in which the sharp binomial bound applies.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.missCut_mem {t : ℝ} (ht : -5e-2 ≤ t) :
  PhyslibColdAtoms.Scattering.BellLaw.missCut t ∈ Set.Icc 1.57 1.76
```

Hypotheses:

- `ht : -5e-2 ≤ t`

### `PhyslibColdAtoms.Scattering.BellLaw.sign_gap`

The chosen cut-off plus the test threshold fits within the bias
measured on the actual number of disagreements.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.sign_gap {x d : ℝ} {m : ℕ} (hx : 0 < x) (hd : 0 ≤ d)
  (hy : 3.325 ^ 2 ≤ d ^ 2 * x) (hm : 0.95 * x ≤ ↑m) :
  1.662 + PhyslibColdAtoms.Scattering.BellLaw.missCut ((↑m - x) / x) ≤ d * √↑m
```

Hypotheses:

- `hx : 0 < x`
- `hd : 0 ≤ d`
- `hy : 3.325 ^ 2 ≤ d ^ 2 * x`
- `hm : 0.95 * x ≤ ↑m`

### `PhyslibColdAtoms.Scattering.BellLaw.sign_envelope`

The conditional binomial tail estimate at a given relative deviation
is bounded by a quadratic all the way to arbitrarily large counts.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.sign_envelope {t : ℝ} (ht : -5e-2 ≤ t) :
  have a := PhyslibColdAtoms.Scattering.BellLaw.missCut t;
  Real.exp (-a ^ 2 / 2) * 0.406 * ((a + 0.85) / (a * (a + 0.85) + 0.981)) ≤
    498e-4 - 0.17 * t + t ^ 2
```

Hypotheses:

- `ht : -5e-2 ≤ t`
