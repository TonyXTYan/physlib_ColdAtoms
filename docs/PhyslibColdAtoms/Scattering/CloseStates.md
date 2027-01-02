# How much `S` changes with the amplitudes of a pair

Module `PhyslibColdAtoms.Scattering.CloseStates`, source [`PhyslibColdAtoms/Scattering/CloseStates.lean`](../../../PhyslibColdAtoms/Scattering/CloseStates.lean).

## Overview

For pairs accepted in the region `D`, the correlation is `cos 2γ`, where `γ` is the angle between
the accepted state and the subspace of agreeing outcomes. Write `P = total (counts D g₀) > 0` for
the reference accepted count. If `sizeOf₂ (g - g₀) ≤ x √P`, the correlation changes by at most
`2x` whenever both totals are positive. The four settings together then cost at most `8x` in `S`.
An error small compared with the full state may be large compared with `√P`.

Multiplying all four counts at one setting by the same positive factor leaves their ratio unchanged.
Acceptance that depends on the outcome can change the correlation. This conditional bound gives no
guarantee of fair sampling.

The same holds for the mean counts of trials that differ in some way, when the amplitudes of each trial are close to the same ones.

## Key results

* `abs_corr_sub_le` : **one correlation changes by at most `2x`.**
* `abs_mean_corr_sub_le` : the same for the mean counts of trials that differ.
* `abs_countCHSH_sub_le` : **`S` changes by at most `8x`.**

## Hypotheses

The counts are those of atoms with a momentum in a region `D`. For the mean, they are measurable functions of the trial.

## A. The angle

### `PhyslibColdAtoms.Scattering.sqrt_sub_sq_le`

Two lengths and two others, in the mean square.

```lean
theorem PhyslibColdAtoms.Scattering.sqrt_sub_sq_le (u v u' v' : ℝ) :
  (√(u ^ 2 + v ^ 2) - √(u' ^ 2 + v' ^ 2)) ^ 2 ≤ (u - u') ^ 2 + (v - v') ^ 2
```

### `PhyslibColdAtoms.Scattering.abs_cos_two_le`

**The cosine of twice an angle** changes by at most `2x` when the vector changes by at most the part `x` of its length.

```lean
theorem PhyslibColdAtoms.Scattering.abs_cos_two_le {a b a' b' x : ℝ} (x0 : 0 ≤ x)
  (h : (a - a') ^ 2 + (b - b') ^ 2 ≤ x ^ 2 * (a' ^ 2 + b' ^ 2)) :
  |(a ^ 2 - b ^ 2) * (a' ^ 2 + b' ^ 2) - (a' ^ 2 - b' ^ 2) * (a ^ 2 + b ^ 2)| ≤
    2 * x * (a ^ 2 + b ^ 2) * (a' ^ 2 + b' ^ 2)
```

Hypotheses:

- `x0 : 0 ≤ x`
- `h : (a - a') ^ 2 + (b - b') ^ 2 ≤ x ^ 2 * (a' ^ 2 + b' ^ 2)`

## B. The counts of a pair

### `PhyslibColdAtoms.Scattering.total`

All pairs that are counted.

```lean
def PhyslibColdAtoms.Scattering.total (N : Fin 2 → Fin 2 → ℝ) : ℝ
```

Definition:

```lean
def total (N : Fin 2 → Fin 2 → ℝ) : ℝ := N 0 0 + N 0 1 + N 1 0 + N 1 1
```

### `PhyslibColdAtoms.Scattering.abs_corr_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_corr_le {N : Fin 2 → Fin 2 → ℝ} (h : ∀ (i j : Fin 2), 0 ≤ N i j) :
  |PhyslibQuantumMechanics.Bell.corr N| ≤ PhyslibColdAtoms.Scattering.total N
```

Hypotheses:

- `h : ∀ (i j : Fin 2), 0 ≤ N i j`

### `PhyslibColdAtoms.Scattering.abs_corr_div_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_corr_div_le {N : Fin 2 → Fin 2 → ℝ}
  (h : ∀ (i j : Fin 2), 0 ≤ N i j) :
  |PhyslibQuantumMechanics.Bell.corr N / PhyslibColdAtoms.Scattering.total N| ≤ 1
```

Hypotheses:

- `h : ∀ (i j : Fin 2), 0 ≤ N i j`

### `PhyslibColdAtoms.Scattering.counts`

The four counts of a pair.

```lean
def PhyslibColdAtoms.Scattering.counts.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (D : Set S)
  (g : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S)) (i j : Fin 2) : ℝ
```

Definition:

```lean
noncomputable def counts (D : Set S) (g : Fin 2 × Fin 2 → Packet S) (i j : Fin 2) : ℝ := countIn D (g (i, j))
```

### `PhyslibColdAtoms.Scattering.countIn_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.countIn_nonneg.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (D : Set S)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) : 0 ≤ PhyslibColdAtoms.Scattering.countIn D f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.counts_close`

The lengths of the parts that agree and that differ, before and after the change.

```lean
theorem PhyslibColdAtoms.Scattering.counts_close.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
  (mD : MeasurableSet D) (g g₀ : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ∃ a b a' b',
    a ^ 2 =
        PhyslibColdAtoms.Scattering.counts D g 0 0 + PhyslibColdAtoms.Scattering.counts D g 1 1 ∧
      b ^ 2 =
          PhyslibColdAtoms.Scattering.counts D g 0 1 + PhyslibColdAtoms.Scattering.counts D g 1 0 ∧
        a' ^ 2 =
            PhyslibColdAtoms.Scattering.counts D g₀ 0 0 +
              PhyslibColdAtoms.Scattering.counts D g₀ 1 1 ∧
          b' ^ 2 =
              PhyslibColdAtoms.Scattering.counts D g₀ 0 1 +
                PhyslibColdAtoms.Scattering.counts D g₀ 1 0 ∧
            (a - a') ^ 2 + (b - b') ^ 2 ≤ PhyslibColdAtoms.Scattering.sizeOf₂ (g - g₀) ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.abs_corr_sub_le`

**The error in the correlation times the new accepted count** is at most `2x` times that
count. The reference count in `D` is positive and its square root sets the amplitude scale.

```lean
theorem PhyslibColdAtoms.Scattering.abs_corr_sub_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
  {g g₀ : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S)} {x : ℝ} (mD : MeasurableSet D)
  (x0 : 0 ≤ x)
  (hT : 0 < PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g₀))
  (h :
    PhyslibColdAtoms.Scattering.sizeOf₂ (g - g₀) ≤
      x * √(PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g₀))) :
  |PhyslibQuantumMechanics.Bell.corr (PhyslibColdAtoms.Scattering.counts D g) -
        PhyslibQuantumMechanics.Bell.corr (PhyslibColdAtoms.Scattering.counts D g₀) /
            PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g₀) *
          PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g)| ≤
    2 * x * PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`
- `x0 : 0 ≤ x`
- `hT : 0 < PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g₀)`
- `h : PhyslibColdAtoms.Scattering.sizeOf₂ (g - g₀) ≤ x * √(PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g₀))`

### `PhyslibColdAtoms.Scattering.one_le_of_total_eq_zero`

When less than all amplitudes change, some pairs are left.

```lean
theorem PhyslibColdAtoms.Scattering.one_le_of_total_eq_zero.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
  {g g₀ : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S)} {x : ℝ} (mD : MeasurableSet D)
  (hT : 0 < PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g₀))
  (h :
    PhyslibColdAtoms.Scattering.sizeOf₂ (g - g₀) ≤
      x * √(PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g₀)))
  (x0 : 0 ≤ x)
  (h0 : PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g) = 0) : 1 ≤ x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`
- `hT : 0 < PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g₀)`
- `h : PhyslibColdAtoms.Scattering.sizeOf₂ (g - g₀) ≤ x * √(PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g₀))`
- `x0 : 0 ≤ x`
- `h0 : PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g) = 0`

### `PhyslibColdAtoms.Scattering.abs_mean_corr_sub_le`

**One correlation from the mean counts of trials that differ** is within `2x` of the one without the changes, when the amplitudes of each trial change by at most the part `x`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_mean_corr_sub_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
  {g₀ : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S)} {x : ℝ} {Ω : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure ν]
  {g : Ω → Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S)} (mD : MeasurableSet D)
  (x0 : 0 ≤ x)
  (hT : 0 < PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g₀))
  (h :
    ∀ (ω : Ω),
      PhyslibColdAtoms.Scattering.sizeOf₂ (g ω - g₀) ≤
        x * √(PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g₀)))
  (hg :
    ∀ (i j : Fin 2),
      MeasureTheory.AEStronglyMeasurable (fun ω => PhyslibColdAtoms.Scattering.counts D (g ω) i j)
        ν) :
  |((PhyslibQuantumMechanics.Bell.corr fun i j =>
            ∫ (ω : Ω), PhyslibColdAtoms.Scattering.counts D (g ω) i j ∂ν) /
          PhyslibColdAtoms.Scattering.total fun i j =>
            ∫ (ω : Ω), PhyslibColdAtoms.Scattering.counts D (g ω) i j ∂ν) -
        PhyslibQuantumMechanics.Bell.corr (PhyslibColdAtoms.Scattering.counts D g₀) /
          PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g₀)| ≤
    2 * x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `[MeasureTheory.IsProbabilityMeasure ν]`
- `mD : MeasurableSet D`
- `x0 : 0 ≤ x`
- `hT : 0 < PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g₀)`
- `h : ∀ (ω : Ω), PhyslibColdAtoms.Scattering.sizeOf₂ (g ω - g₀) ≤ x * √(PhyslibColdAtoms.Scattering.total (PhyslibColdAtoms.Scattering.counts D g₀))`
- `hg : ∀ (i j : Fin 2), MeasureTheory.AEStronglyMeasurable (fun ω => PhyslibColdAtoms.Scattering.counts D (g ω) i j) ν`

### `PhyslibColdAtoms.Scattering.abs_countCHSH_sub_le`

**`S` changes by at most `8x`** when each correlation changes by at most `2x`.

```lean
theorem PhyslibColdAtoms.Scattering.abs_countCHSH_sub_le {x : ℝ} {N N' : ℝ → ℝ → Fin 2 → Fin 2 → ℝ}
  {a₀ a₁ b₀ b₁ : ℝ}
  (h :
    ∀ φ₁ ∈ {a₀, a₁},
      ∀ φ₂ ∈ {b₀, b₁},
        |PhyslibQuantumMechanics.Bell.corr (N φ₁ φ₂) / PhyslibColdAtoms.Scattering.total (N φ₁ φ₂) -
              PhyslibQuantumMechanics.Bell.corr (N' φ₁ φ₂) /
                PhyslibColdAtoms.Scattering.total (N' φ₁ φ₂)| ≤
          2 * x) :
  |PhyslibColdAtoms.Scattering.countCHSH N a₀ a₁ b₀ b₁ -
        PhyslibColdAtoms.Scattering.countCHSH N' a₀ a₁ b₀ b₁| ≤
    8 * x
```

Hypotheses:

- `h : ∀ φ₁ ∈ {a₀, a₁}, ∀ φ₂ ∈ {b₀, b₁}, |PhyslibQuantumMechanics.Bell.corr (N φ₁ φ₂) / PhyslibColdAtoms.Scattering.total (N φ₁ φ₂) - PhyslibQuantumMechanics.Bell.corr (N' φ₁ φ₂) / PhyslibColdAtoms.Scattering.total (N' φ₁ φ₂)| ≤ 2 * x`
