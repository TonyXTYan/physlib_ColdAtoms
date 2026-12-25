# Summable bounds for all partial waves

Module `PhyslibColdAtoms.Scattering.HighWaveSeries`, source [`PhyslibColdAtoms/Scattering/HighWaveSeries.lean`](../../../PhyslibColdAtoms/Scattering/HighWaveSeries.lean).

## Overview

The results of `HighWaveSizes` for the partial waves of a potential with `|U| ≤ D/r⁶`, in a form
that can be summed over `l`. From some `l` on, every wave is a `HighWave`: no condition on the energy
or on the lower waves is needed. Relative to the amplitude far away, near any distance the waves
fall at least as `1/(l+1)⁹`, and at all distances from `r₁` on they differ from the free waves by at
most a constant times `1/(l+1)³`.

## Key results

* `LongTail.eventually_highWave` : every wave from some `l` on is a high wave.
* `LongTail.exists_value_bound` : the size of the waves near a given distance.
* `LongTail.exists_free_dist` : the distance to the free waves, at all distances.

## A. The start of the wave

### `PhyslibColdAtoms.Scattering.ShortRange.radial_start`

Close to the core, or to the centre, a wave with `l ≥ 10` has `r u' ≥ 10 u`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.radial_start (S : PhyslibColdAtoms.Scattering.ShortRange)
  {l : ℕ} (hl : 10 ≤ l) (k : ℝ) :
  ∀ᶠ (r : ℝ) in nhdsWithin S.core (Set.Ioi S.core),
    0 < S.radial l k r ∧ 10 * S.radial l k r ≤ r * S.radialSlope l k r
```

Hypotheses:

- `hl : 10 ≤ l`

### `PhyslibColdAtoms.Scattering.LongTail.radial_start`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.radial_start (L : PhyslibColdAtoms.Scattering.LongTail) {l : ℕ}
  (hl : 10 ≤ l) (k : ℝ) :
  ∀ᶠ (r : ℝ) in nhdsWithin L.core (Set.Ioi L.core),
    0 < L.radial l k r ∧ 10 * L.radial l k r ≤ r * L.radialSlope l k r
```

Hypotheses:

- `hl : 10 ≤ l`

## B. Every large enough `l`

### `PhyslibColdAtoms.Scattering.LongTail.rootL`

`√√(l(l+1))`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.rootL (l : ℕ) : ℝ
```

Definition:

```lean
noncomputable def rootL (l : ℕ) : ℝ := Real.sqrt (Real.sqrt (l * (l + 1)))
```

### `PhyslibColdAtoms.Scattering.LongTail.rootL_facts`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.rootL_facts {l : ℕ} (hl : 1 ≤ l) :
  0 < PhyslibColdAtoms.Scattering.LongTail.rootL l ∧
    (PhyslibColdAtoms.Scattering.LongTail.rootL l ^ 2) ^ 2 = ↑l * (↑l + 1) ∧
      ↑l ≤ PhyslibColdAtoms.Scattering.LongTail.rootL l ^ 2 ∧
        1 ≤ PhyslibColdAtoms.Scattering.LongTail.rootL l ∧
          PhyslibColdAtoms.Scattering.LongTail.rootL l ≤ ↑l + 1
```

Hypotheses:

- `hl : 1 ≤ l`

### `PhyslibColdAtoms.Scattering.LongTail.highWave_of_large`

A wave with a large enough `l` is a high wave.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.highWave_of_large {L : PhyslibColdAtoms.Scattering.LongTail}
  {D k : ℝ} (hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) {l : ℕ}
  (hl : 10 + 2 * (90 + (L.bound + D)) + 64 * D * k ^ 4 + 2 * k * L.core ≤ ↑l) :
  PhyslibColdAtoms.Scattering.HighWave L.U l k L.core D (L.bound + D)
    (PhyslibColdAtoms.Scattering.LongTail.rootL l) (L.radial l k) (L.radialSlope l k)
```

Hypotheses:

- `hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `hl : 10 + 2 * (90 + (L.bound + D)) + 64 * D * k ^ 4 + 2 * k * L.core ≤ ↑l`

### `PhyslibColdAtoms.Scattering.LongTail.eventually_highWave_le`

**From some `l` on every wave is a high wave**, for any potential of this kind and all wave
numbers up to `K` at once.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.eventually_highWave_le
  {L : PhyslibColdAtoms.Scattering.LongTail} {D : ℝ}
  (hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6) (K : ℝ) :
  ∀ᶠ (l : ℕ) in Filter.atTop,
    ∀ (k : ℝ),
      0 < k →
        k ≤ K →
          PhyslibColdAtoms.Scattering.HighWave L.U l k L.core D (L.bound + D)
            (PhyslibColdAtoms.Scattering.LongTail.rootL l) (L.radial l k) (L.radialSlope l k)
```

Hypotheses:

- `hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6`

### `PhyslibColdAtoms.Scattering.LongTail.eventually_highWave`

**From some `l` on every wave is a high wave**, for any potential of this kind and any energy.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.eventually_highWave {L : PhyslibColdAtoms.Scattering.LongTail}
  {D k : ℝ} (hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) :
  ∀ᶠ (l : ℕ) in Filter.atTop,
    PhyslibColdAtoms.Scattering.HighWave L.U l k L.core D (L.bound + D)
      (PhyslibColdAtoms.Scattering.LongTail.rootL l) (L.radial l k) (L.radialSlope l k)
```

Hypotheses:

- `hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.farNorm`

The amplitude far away, `√(A² + B²)`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.farNorm (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def farNorm (L : LongTail) (l : ℕ) (k : ℝ) : ℝ :=
  Real.sqrt (L.farSin l k ^ 2 + L.farCos l k ^ 2)
```

### `PhyslibColdAtoms.Scattering.LongTail.farNorm_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.farNorm_nonneg {L : PhyslibColdAtoms.Scattering.LongTail}
  {k : ℝ} (l : ℕ) : 0 ≤ L.farNorm l k
```

### `PhyslibColdAtoms.Scattering.LongTail.farNorm_sq`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.farNorm_sq {L : PhyslibColdAtoms.Scattering.LongTail} {k : ℝ}
  (l : ℕ) : L.farNorm l k ^ 2 = L.farSin l k ^ 2 + L.farCos l k ^ 2
```

### `PhyslibColdAtoms.Scattering.LongTail.exists_value_bound_start_le`

**The size of the high waves from the core on**, for all wave numbers up to `K` at once: up to any
distance they fall faster than `1/(l+1)⁹`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_value_bound_start_le
  {L : PhyslibColdAtoms.Scattering.LongTail} {D : ℝ}
  (hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6) (K : ℝ) {b : ℝ} (hb0 : 0 < b) :
  ∀ᶠ (l : ℕ) in Filter.atTop,
    ∀ (k : ℝ),
      0 < k →
        k ≤ K →
          ∀ (x : ℝ),
            L.core < x →
              x ≤ 2 * b → |L.radial l k x| ≤ 3 * (8 * K * b) ^ 10 * ((↑l + 1) ^ 9)⁻¹ * L.farNorm l k
```

Hypotheses:

- `hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6`
- `hb0 : 0 < b`

### `PhyslibColdAtoms.Scattering.LongTail.exists_value_bound_start`

**The size of the high waves from the core on**: up to any distance they fall faster than
`1/(l+1)⁹`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_value_bound_start
  {L : PhyslibColdAtoms.Scattering.LongTail} {D k : ℝ}
  (hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) {b : ℝ} (hb0 : 0 < b) :
  ∀ᶠ (l : ℕ) in Filter.atTop,
    ∀ (x : ℝ),
      L.core < x →
        x ≤ 2 * b → |L.radial l k x| ≤ 3 * (8 * k * b) ^ 10 * ((↑l + 1) ^ 9)⁻¹ * L.farNorm l k
```

Hypotheses:

- `hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `hb0 : 0 < b`

### `PhyslibColdAtoms.Scattering.LongTail.exists_value_bound`

**The size of the high waves near a given distance**: they fall faster than `1/(l+1)⁹`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_value_bound {L : PhyslibColdAtoms.Scattering.LongTail}
  {D k : ℝ} (hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) {a b : ℝ}
  (ha : L.core < a) (hab : a ≤ b) :
  ∃ K,
    0 ≤ K ∧
      ∀ᶠ (l : ℕ) in Filter.atTop,
        ∀ r ∈ Set.Icc a b,
          |L.radial l k r| ≤ K * ((↑l + 1) ^ 9)⁻¹ * L.farNorm l k ∧
            |L.radialSlope l k r| ≤ K * ((↑l + 1) ^ 9)⁻¹ * L.farNorm l k
```

Hypotheses:

- `hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `ha : L.core < a`
- `hab : a ≤ b`

### `PhyslibColdAtoms.Scattering.LongTail.freeS_bound_of`

The free waves up to the distance `X`, from a bound for one series.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.freeS_bound_of {X C : ℝ} (hX : 0 < X)
  (hCX : ∀ (l : ℕ), X ^ l / ↑(2 * l + 1).doubleFactorial ≤ C * ((↑l + 1) ^ 10)⁻¹) :
  0 ≤ (1 + X + X ^ 2) * C ∧
    ∀ (x : ℝ),
      0 < x →
        x ≤ X →
          ∀ (l : ℕ),
            |PhyslibColdAtoms.Scattering.freeS l x| ≤ (1 + X + X ^ 2) * C * ((↑l + 1) ^ 9)⁻¹ ∧
              |PhyslibColdAtoms.Scattering.freeS' l x| ≤ (1 + X + X ^ 2) * C * ((↑l + 1) ^ 9)⁻¹
```

Hypotheses:

- `hX : 0 < X`
- `hCX : ∀ (l : ℕ), X ^ l / ↑(2 * l + 1).doubleFactorial ≤ C * ((↑l + 1) ^ 10)⁻¹`

### `PhyslibColdAtoms.Scattering.LongTail.exists_freeS_bound`

The free waves up to a given distance fall faster than `1/(l+1)⁹`, and so do their slopes.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_freeS_bound {X : ℝ} (hX : 0 < X) :
  ∃ E,
    0 ≤ E ∧
      ∀ (x : ℝ),
        0 < x →
          x ≤ X →
            ∀ (l : ℕ),
              |PhyslibColdAtoms.Scattering.freeS l x| ≤ E * ((↑l + 1) ^ 9)⁻¹ ∧
                |PhyslibColdAtoms.Scattering.freeS' l x| ≤ E * ((↑l + 1) ^ 9)⁻¹
```

Hypotheses:

- `hX : 0 < X`

### `PhyslibColdAtoms.Scattering.LongTail.exists_free_dist_range`

**The distance of the high waves to the free ones**, at every radius from `r₁` on and for a range
of wave numbers at once: it falls as `1/σ⁷` with `σ² ≈ l`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_free_dist_range
  {L : PhyslibColdAtoms.Scattering.LongTail} {D : ℝ}
  (hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : k₁ ≤ k₂)
  {r₁ : ℝ} (hr₁ : L.core < r₁) :
  ∃ K,
    0 ≤ K ∧
      ∀ᶠ (l : ℕ) in Filter.atTop,
        ∀ k ∈ Set.Icc k₁ k₂,
          ∀ (r : ℝ),
            r₁ ≤ r →
              |L.radial l k r - L.farSin l k * PhyslibColdAtoms.Scattering.freeS l (k * r)| ≤
                  K * (PhyslibColdAtoms.Scattering.LongTail.rootL l ^ 7)⁻¹ * L.farNorm l k ∧
                |L.farCos l k * PhyslibColdAtoms.Scattering.freeS l (k * r)| ≤
                  K * (PhyslibColdAtoms.Scattering.LongTail.rootL l ^ 7)⁻¹ * L.farNorm l k
```

Hypotheses:

- `hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk₂ : k₁ ≤ k₂`
- `hr₁ : L.core < r₁`

### `PhyslibColdAtoms.Scattering.LongTail.exists_free_dist`

**The distance of the high waves to the free ones**, at every radius from `r₁` on: it falls as
`1/(l+1)³`, which leaves a convergent series after the weight `2l + 1`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_free_dist {L : PhyslibColdAtoms.Scattering.LongTail}
  {D k : ℝ} (hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) {r₁ : ℝ}
  (hr₁ : L.core < r₁) :
  ∃ K,
    0 ≤ K ∧
      ∀ᶠ (l : ℕ) in Filter.atTop,
        ∀ (r : ℝ),
          r₁ ≤ r →
            |L.radial l k r - L.farSin l k * PhyslibColdAtoms.Scattering.freeS l (k * r)| ≤
                K * ((↑l + 1) ^ 3)⁻¹ * L.farNorm l k ∧
              |L.farCos l k * PhyslibColdAtoms.Scattering.freeS l (k * r)| ≤
                K * ((↑l + 1) ^ 3)⁻¹ * L.farNorm l k
```

Hypotheses:

- `hD : ∀ (r : ℝ), L.core < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `hr₁ : L.core < r₁`
