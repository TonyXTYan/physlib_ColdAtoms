# The cost of the spectral remainder estimate

Module `PhyslibColdAtoms.Mixtures.SpectralBudget`, source [`PhyslibColdAtoms/Mixtures/SpectralBudget.lean`](../../../PhyslibColdAtoms/Mixtures/SpectralBudget.lean).

## Overview

The spectral estimate for contact scattering gives a scalar upper
bound on the squared remainder cost. Its first term is proportional
to ε²(Q + log t)². Its second term contains the square of the sum
of √(t/Q) and t/L. Separating these two terms with the elementary
square inequality gives contributions proportional to ε²Q² and
ε²tQ³/L².

The constants M, C and D are fixed across boxes. In the application
M controls the squared phase weights at the incident energy per unit
volume and time, C controls the shifted phase sums and D bounds the
number of sites per (LQ)³.

## Key results

* `spectralCostBound_bounds` gives finite upper and lower estimates.
* `tendsto_spectralCostBound` gives two sufficient conditions for decay.
* `tendsto_spectralCostBound_zero_iff` proves necessity for this scalar
  upper bound when the reference coupling is nonzero.

## Hypotheses

Take positive M, C and D. The side L, observation time t and cut-off Q
tend to infinity. The scale ε is real and may change sign. No mesh
condition is needed for the scalar equivalence itself. The lower
estimate gives no lower bound on the error of the exact evolution.

### `PhyslibColdAtoms.Mixtures.Contact.spectralCostBound`

Upper bound on the squared remainder cost in the scaled rate,
with coupling εg and constants M, C and D independent of L, t and Q.

```lean
def PhyslibColdAtoms.Mixtures.Contact.spectralCostBound (L t Q ε g M C D : ℝ) : ℝ
```

Definition:

```lean
noncomputable def spectralCostBound (L t Q ε g M C D : ℝ) : ℝ :=
  ε ^ 2 * g ^ 4 * (72 * (C * (Q + log t)) ^ 2 * M +
    2 * (C * (√(t / Q) + t / L)) ^ 2 * D * Q ^ 3 / t)
```

### `PhyslibColdAtoms.Mixtures.Contact.spectralCostBound_bounds`

**Two-sided scalar estimate.** The lower estimate drops √(t/Q)
from the nonnegative sum in the square. The upper estimate uses
twice the sum of the squares.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.spectralCostBound_bounds {L t Q D : ℝ} (hL : 0 < L) (ht : 0 < t)
  (hQ : 0 < Q) (hD : 0 ≤ D) (ε g M C : ℝ) :
  have a := 72 * g ^ 4 * C ^ 2 * M;
  have b := 2 * g ^ 4 * C ^ 2 * D;
  have x := (ε * (Q + Real.log t)) ^ 2;
  have y := ε ^ 2 * t * Q ^ 3 / L ^ 2;
  a * x + b * y ≤ PhyslibColdAtoms.Mixtures.Contact.spectralCostBound L t Q ε g M C D ∧
    PhyslibColdAtoms.Mixtures.Contact.spectralCostBound L t Q ε g M C D ≤
      a * x + 2 * b * ((ε * Q) ^ 2 + y)
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`
- `hQ : 0 < Q`
- `hD : 0 ≤ D`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_spectralCostBound`

**Decay of the spectral cost bound.** The combined condition on
Q and log t also bounds the term ε²Q² since t eventually exceeds one.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_spectralCostBound {L t Q ε : ℕ → ℝ} (g : ℝ) {M C D : ℝ}
  (hM : 0 < M) (hC : 0 < C) (hD : 0 < D) (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
  (hweak : Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0))
  (hslope : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 / L n ^ 2) Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun n => PhyslibColdAtoms.Mixtures.Contact.spectralCostBound (L n) (t n) (Q n) (ε n) g M C D)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hM : 0 < M`
- `hC : 0 < C`
- `hD : 0 < D`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hweak : Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0)`
- `hslope : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 / L n ^ 2) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_spectralCostBound_zero_iff`

**Criterion for the spectral cost bound.** At nonzero reference
coupling both conditions are necessary for the scalar bound to vanish.
The physical rate could still converge under weaker assumptions.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_spectralCostBound_zero_iff {L t Q ε : ℕ → ℝ} {g : ℝ}
  (hg : g ≠ 0) {M C D : ℝ} (hM : 0 < M) (hC : 0 < C) (hD : 0 < D)
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop) :
  Filter.Tendsto
      (fun n => PhyslibColdAtoms.Mixtures.Contact.spectralCostBound (L n) (t n) (Q n) (ε n) g M C D)
      Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 / L n ^ 2) Filter.atTop (nhds 0)
```

Hypotheses:

- `hg : g ≠ 0`
- `hM : 0 < M`
- `hC : 0 < C`
- `hD : 0 < D`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
