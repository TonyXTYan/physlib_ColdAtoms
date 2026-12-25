# The scattering amplitude at high energy

Module `PhyslibColdAtoms.Scattering.HighEnergy`, source [`PhyslibColdAtoms/Scattering/HighEnergy.lean`](../../../PhyslibColdAtoms/Scattering/HighEnergy.lean).

## Overview

A Gaussian packet has all momenta, so its scattered part needs the amplitude `f` at every wave number `k`. For a packet the tail of the Gaussian falls faster than any exponential. It is enough to know that `k f` grows at most like an
exponential of `k`, and that is what this file proves, for the whole potential with its core and its tail.

Only the waves with `l` up to a power of `k` feel the core. Each of them has at most the amplitude `1/k`. All higher waves are small, with explicit bounds.

## Key results

* `ExpBound` : a function of `k > 0` that grows at most like an exponential.
* `LongTail.expBound_amplitude` : **`k f` grows at most like an exponential of `k`**, for all directions at once.

## A. At most an exponential

### `PhyslibColdAtoms.Scattering.ExpBound`

The function grows at most like an exponential, from `k = 0` on.

```lean
def PhyslibColdAtoms.Scattering.ExpBound (g : ℝ → ℝ) : Prop
```

Definition:

```lean
def ExpBound (g : ℝ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 0 < k → |g k| ≤ C * Real.exp (C * k)
```

### `PhyslibColdAtoms.Scattering.ExpBound.mono`

```lean
theorem PhyslibColdAtoms.Scattering.ExpBound.mono {f g : ℝ → ℝ}
  (hg : PhyslibColdAtoms.Scattering.ExpBound g) (h : ∀ (k : ℝ), 0 < k → |f k| ≤ |g k|) :
  PhyslibColdAtoms.Scattering.ExpBound f
```

Hypotheses:

- `hg : PhyslibColdAtoms.Scattering.ExpBound g`
- `h : ∀ (k : ℝ), 0 < k → |f k| ≤ |g k|`

### `PhyslibColdAtoms.Scattering.ExpBound.const`

```lean
theorem PhyslibColdAtoms.Scattering.ExpBound.const (c : ℝ) : PhyslibColdAtoms.Scattering.ExpBound fun x => c
```

### `PhyslibColdAtoms.Scattering.ExpBound.id`

```lean
theorem PhyslibColdAtoms.Scattering.ExpBound.id : PhyslibColdAtoms.Scattering.ExpBound fun k => k
```

### `PhyslibColdAtoms.Scattering.ExpBound.exp`

```lean
theorem PhyslibColdAtoms.Scattering.ExpBound.exp (c : ℝ) :
  PhyslibColdAtoms.Scattering.ExpBound fun k => Real.exp (c * k)
```

### `PhyslibColdAtoms.Scattering.ExpBound.add`

```lean
theorem PhyslibColdAtoms.Scattering.ExpBound.add {f g : ℝ → ℝ} (hf : PhyslibColdAtoms.Scattering.ExpBound f)
  (hg : PhyslibColdAtoms.Scattering.ExpBound g) :
  PhyslibColdAtoms.Scattering.ExpBound fun k => f k + g k
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.ExpBound f`
- `hg : PhyslibColdAtoms.Scattering.ExpBound g`

### `PhyslibColdAtoms.Scattering.ExpBound.mul`

```lean
theorem PhyslibColdAtoms.Scattering.ExpBound.mul {f g : ℝ → ℝ} (hf : PhyslibColdAtoms.Scattering.ExpBound f)
  (hg : PhyslibColdAtoms.Scattering.ExpBound g) :
  PhyslibColdAtoms.Scattering.ExpBound fun k => f k * g k
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.ExpBound f`
- `hg : PhyslibColdAtoms.Scattering.ExpBound g`

### `PhyslibColdAtoms.Scattering.ExpBound.pow`

```lean
theorem PhyslibColdAtoms.Scattering.ExpBound.pow {f : ℝ → ℝ} (hf : PhyslibColdAtoms.Scattering.ExpBound f)
  (n : ℕ) : PhyslibColdAtoms.Scattering.ExpBound fun k => f k ^ n
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.ExpBound f`

### `PhyslibColdAtoms.Scattering.ExpBound.const_mul`

```lean
theorem PhyslibColdAtoms.Scattering.ExpBound.const_mul {f : ℝ → ℝ} (c : ℝ)
  (hf : PhyslibColdAtoms.Scattering.ExpBound f) :
  PhyslibColdAtoms.Scattering.ExpBound fun k => c * f k
```

Hypotheses:

- `hf : PhyslibColdAtoms.Scattering.ExpBound f`

## B. One high wave

### `PhyslibColdAtoms.Scattering.exists_series_bound`

`(2l+1)‼` grows faster than `l!` times any power.

```lean
theorem PhyslibColdAtoms.Scattering.exists_series_bound :
  ∃ C,
    0 ≤ C ∧
      ∀ (X : ℝ),
        0 < X → ∀ (l : ℕ), X ^ l / ↑(2 * l + 1).doubleFactorial ≤ C * Real.exp X * ((↑l + 1) ^ 10)⁻¹
```

### `PhyslibColdAtoms.Scattering.LongTail.abs_farCos_le`

**The size of a high wave far away**, with every constant explicit.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.abs_farCos_le {L : PhyslibColdAtoms.Scattering.LongTail}
  {D k : ℝ} (hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) {l : ℕ}
  (hl : 10 + 2 * (90 + (L.bound + D)) + 64 * D * k ^ 4 + 2 * k * L.core ≤ ↑l) {r₁ E : ℝ}
  (hr₁ : L.core < r₁) (h2 : 4 * k * r₁ ≤ ↑l) (hE : 0 ≤ E)
  (e0 : |PhyslibColdAtoms.Scattering.freeS l (k * r₁)| ≤ E * ((↑l + 1) ^ 9)⁻¹)
  (e1 : |PhyslibColdAtoms.Scattering.freeS' l (k * r₁)| ≤ E * ((↑l + 1) ^ 9)⁻¹) (hl1 : 1 ≤ l) :
  |L.farCos l k| ≤
    (3 * (4 * k * r₁) ^ 4 + E + 2304 * D * k ^ 4 + 24 * E * (4 * k * r₁) ^ 3 +
          6 * E * (4 * k * r₁) ^ 4) *
        (PhyslibColdAtoms.Scattering.LongTail.rootL l ^ 7)⁻¹ *
      L.farNorm l k
```

Hypotheses:

- `hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `hl : 10 + 2 * (90 + (L.bound + D)) + 64 * D * k ^ 4 + 2 * k * L.core ≤ ↑l`
- `hr₁ : L.core < r₁`
- `h2 : 4 * k * r₁ ≤ ↑l`
- `hE : 0 ≤ E`
- `e0 : |PhyslibColdAtoms.Scattering.freeS l (k * r₁)| ≤ E * ((↑l + 1) ^ 9)⁻¹`
- `e1 : |PhyslibColdAtoms.Scattering.freeS' l (k * r₁)| ≤ E * ((↑l + 1) ^ 9)⁻¹`
- `hl1 : 1 ≤ l`

### `PhyslibColdAtoms.Scattering.LongTail.mul_norm_partialAmplitude`

No partial amplitude is larger than `1/k`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.mul_norm_partialAmplitude
  {L : PhyslibColdAtoms.Scattering.LongTail} {k : ℝ} (hk : 0 < k) (l : ℕ) :
  k * ‖L.partialAmplitude l k‖ = |L.farCos l k| / L.farNorm l k
```

Hypotheses:

- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.expBound_amplitude`

**`k f` grows at most like an exponential of `k`**, for all directions at once.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.expBound_amplitude {L : PhyslibColdAtoms.Scattering.LongTail}
  {D : ℝ} (hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6) :
  ∃ g,
    PhyslibColdAtoms.Scattering.ExpBound g ∧
      ∀ (k : ℝ),
        0 < k →
          0 ≤ g k ∧
            ∀ (e : PhyslibColdAtoms.Scattering.Space3),
              ‖e‖ = 1 →
                ∀ (n : ↑PhyslibColdAtoms.Scattering.Direction), k * ‖L.fullAmplitude k e n‖ ≤ g k
```

Hypotheses:

- `hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6`
