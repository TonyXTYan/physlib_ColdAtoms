# A bound uniform in the energy gap

Module `PhyslibColdAtoms.Mixtures.SpectralEnvelope`, source [`PhyslibColdAtoms/Mixtures/SpectralEnvelope.lean`](../../../PhyslibColdAtoms/Mixtures/SpectralEnvelope.lean).

## Overview

When counting modes near a variable energy gap y, the radius of the
corresponding shell can grow as the square root of |y|. A factor of
log(tQ²) multiplies this radius in the sum over energy intervals.

The logarithm grows at most as a constant times the fourth root of tQ.
Completing the square bounds the product of the radius and the logarithm
by a term proportional to Q and a term proportional to √(t/Q) times |y|.
This separates the part independent of y from the part linear in |y|.

## Key results

* `exists_spectral_envelope` gives the bound with one constant valid
  for all gaps, times, box sizes and cut-offs in the stated range.

## Hypotheses

The coefficients are nonnegative. The observation time t and cut-off Q
are at least one, the side L is positive and t/L is at most one.
The gap y may be positive, negative or zero.

### `PhyslibColdAtoms.Mixtures.Contact.exists_spectral_envelope`

**Uniform bound with linear dependence on the magnitude of the gap.**
A radius bounded by d + f√|y| gives a logarithmic term and a term from
the finite lattice spacing. One constant depending only on the five
coefficients controls both contributions for every y.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exists_spectral_envelope {a b c d f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
  (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) :
  ∃ C,
    0 < C ∧
      ∀ {L t Q : ℝ},
        0 < L →
          1 ≤ t →
            1 ≤ Q →
              t / L ≤ 1 →
                ∀ (y : ℝ),
                  have B := d + f * √|y|;
                  a * Q + b * B * Real.log (t * Q ^ 2) + c * B ^ 2 * (t / L) ≤
                    C * (Q + Real.log t) + C * (√(t / Q) + t / L) * |y|
```

Hypotheses:

- `ha : 0 ≤ a`
- `hb : 0 ≤ b`
- `hc : 0 ≤ c`
- `hd : 0 ≤ d`
- `hf : 0 ≤ f`
