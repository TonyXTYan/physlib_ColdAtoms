# Sign separation at moderate disagreement counts

Module `PhyslibColdAtoms.Scattering.BellSeparation`, source [`PhyslibColdAtoms/Scattering/BellSeparation.lean`](../../../PhyslibColdAtoms/Scattering/BellSeparation.lean).

## Overview

Let x be the mean number of disagreements and d the bias of a positive
sign. A fluctuation of at most 3.75 √x below the mean leaves a useful
lower bound on the observed count m. Write u = √x. To guarantee a
margin c it suffices to check c² u³ ≤ 420² (u − 3.75). A chord of the
cubic between the endpoints of the allowed interval gives this bound.

## Key results

* `BellLaw.sign_separation` guarantees a margin of 3.34 for 6400 or
  more disagreements, and five below that threshold. It also rules
  out a zero count on the stated event.

## Hypotheses

The mean x is between zero and 12000 and the expected signed total
d x is at least 420. The bias is at most one. The implication is
deterministic and assumes only the stated lower bound on the count m.

### `PhyslibColdAtoms.Scattering.BellLaw.sign_separation`

The deviation condition gives a nonzero disagreement count. A low
count forces a stronger sign bias, giving the larger margin of five.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.sign_separation {x d : ℝ} {m : ℕ} (hx : 0 ≤ x) (hx' : x ≤ 12000)
  (hu : d ≤ 1) (hy : 420 ≤ d * x) (hm : x - 3.75 * √x ≤ ↑m) :
  0 < m ∧ (6400 ≤ m → 3.34 ≤ d * √↑m) ∧ (m < 6400 → 5 ≤ d * √↑m)
```

Hypotheses:

- `hx : 0 ≤ x`
- `hx' : x ≤ 12000`
- `hu : d ≤ 1`
- `hy : 420 ≤ d * x`
- `hm : x - 3.75 * √x ≤ ↑m`
