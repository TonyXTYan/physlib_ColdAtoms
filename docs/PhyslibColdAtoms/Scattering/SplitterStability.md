# A Bell score with errors on both splitters and detector loss

Module `PhyslibColdAtoms.Scattering.SplitterStability`, source [`PhyslibColdAtoms/Scattering/SplitterStability.lean`](../../../PhyslibColdAtoms/Scattering/SplitterStability.lean).

## Overview

In the sum of squares for the deficit below the Tsirelson bound, keep
the actual deficit of the reference measurement. The two deviations on
Bob's side undergo an orthogonal change of coordinates, so the sum of
their squared lengths is unchanged. This permits a useful estimate even
when the two incident branches are imperfectly matched.

## Key results

* `vectorCHSH_perturbation` controls the new deficit by the old one and
  the sum of the four squared vector errors.
* `lossyCHSH_lower` permits an error of 0.02 in each signed vector per
  unit input norm, with 85% efficiency and a score of +1 for every miss.

## Hypotheses

The four signed vectors and their references have the length of the
input. Each local setting has a single vector independent of the other
station's choice. For the lossy bound the first reference setting on
each side has zero expectation. Losses are independent of the outcomes
and of each other.

### `PhyslibColdAtoms.Scattering.vectorCHSH_perturbation`

A quantitative perturbation inequality for four local observables
with the same squared norm `T`. It does not require a maximising reference.

```lean
theorem PhyslibColdAtoms.Scattering.vectorCHSH_perturbation.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {T : ℝ} {a b c d x y z t : V} (ha : ‖a‖ ^ 2 = T) (hb : ‖b‖ ^ 2 = T)
  (hc : ‖c‖ ^ 2 = T) (hd : ‖d‖ ^ 2 = T) (hx : ‖x‖ ^ 2 = T) (hy : ‖y‖ ^ 2 = T) (hz : ‖z‖ ^ 2 = T)
  (ht : ‖t‖ ^ 2 = T) :
  √2 * (2 * √2 * T - PhyslibColdAtoms.Scattering.vectorCHSH x y z t) ≤
    5 / 4 * (√2 * (2 * √2 * T - PhyslibColdAtoms.Scattering.vectorCHSH a b c d)) +
      10 * (‖x - a‖ ^ 2 + ‖y - b‖ ^ 2 + ‖z - c‖ ^ 2 + ‖t - d‖ ^ 2)
```

Hypotheses:

- `ha : ‖a‖ ^ 2 = T`
- `hb : ‖b‖ ^ 2 = T`
- `hc : ‖c‖ ^ 2 = T`
- `hd : ‖d‖ ^ 2 = T`
- `hx : ‖x‖ ^ 2 = T`
- `hy : ‖y‖ ^ 2 = T`
- `hz : ‖z‖ ^ 2 = T`
- `ht : ‖t‖ ^ 2 = T`

### `PhyslibColdAtoms.Scattering.lossyCHSH_lower`

The four-setting score including the single and double misses. The
parameter `D` bounds the squared mismatch between the paired branches.
All scores are weighted by the input norm squared `T`.

```lean
theorem PhyslibColdAtoms.Scattering.lossyCHSH_lower.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {T D : ℝ} {f a b c d x y z t : V} (hf : ‖f‖ ^ 2 = T) (hD : 0 ≤ D)
  (ha : ‖a‖ ^ 2 = T) (hb : ‖b‖ ^ 2 = T) (hc : ‖c‖ ^ 2 = T) (hd : ‖d‖ ^ 2 = T) (hx : ‖x‖ ^ 2 = T)
  (hy : ‖y‖ ^ 2 = T) (hz : ‖z‖ ^ 2 = T) (ht : ‖t‖ ^ 2 = T) (h₁ : ‖x - a‖ ≤ 2e-2 * √T)
  (h₂ : ‖y - b‖ ≤ 2e-2 * √T) (h₃ : ‖z - c‖ ≤ 2e-2 * √T) (h₄ : ‖t - d‖ ≤ 2e-2 * √T)
  (ma : inner ℝ a f = 0) (mc : inner ℝ c f = 0)
  (ideal : PhyslibColdAtoms.Scattering.vectorCHSH a b c d = 2 * √2 * (T - D)) :
  2.0698 * T - 2.555 * D ≤
    (17 / 20) ^ 2 * PhyslibColdAtoms.Scattering.vectorCHSH x y z t +
        2 * (17 / 20) * (3 / 20) * (inner ℝ x f + inner ℝ z f) +
      2 * (3 / 20) ^ 2 * T
```

Hypotheses:

- `hf : ‖f‖ ^ 2 = T`
- `hD : 0 ≤ D`
- `ha : ‖a‖ ^ 2 = T`
- `hb : ‖b‖ ^ 2 = T`
- `hc : ‖c‖ ^ 2 = T`
- `hd : ‖d‖ ^ 2 = T`
- `hx : ‖x‖ ^ 2 = T`
- `hy : ‖y‖ ^ 2 = T`
- `hz : ‖z‖ ^ 2 = T`
- `ht : ‖t‖ ^ 2 = T`
- `h₁ : ‖x - a‖ ≤ 2e-2 * √T`
- `h₂ : ‖y - b‖ ≤ 2e-2 * √T`
- `h₃ : ‖z - c‖ ≤ 2e-2 * √T`
- `h₄ : ‖t - d‖ ≤ 2e-2 * √T`
- `ma : inner ℝ a f = 0`
- `mc : inner ℝ c f = 0`
- `ideal : PhyslibColdAtoms.Scattering.vectorCHSH a b c d = 2 * √2 * (T - D)`
