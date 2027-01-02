# Near its maximum, `S` loses only the square of an error

Module `PhyslibColdAtoms.Scattering.SquareLoss`, source [`PhyslibColdAtoms/Scattering/SquareLoss.lean`](../../../PhyslibColdAtoms/Scattering/SquareLoss.lean).

## Overview

`S` of a pair of atoms is `⟪u₀, v₀⟫ + ⟪u₀, v₁⟫ + ⟪u₁, v₀⟫ - ⟪u₁, v₁⟫` for four vectors: `u₀` and `u₁` belong to the two settings of the first atom, `v₀` and `v₁` to those of the second one. That each vector
belongs to a setting of one atom alone is what makes `S` lose only the square of an error, because `2√2 - S` is a sum of squares (Tsirelson's identity).

## Key results

* `vectorCHSH_identity` : **`√2 (2√2 T - S)` is a sum of squares** and of what the four vectors lack in length.
* `inner_ge_of_vectorCHSH` : when `S` is near its maximum, each of the four correlations has the right sign.
* `vectorCHSH_loss_le` : **vectors that are off by at most `d` lose at most of the order `d²`.**

## Hypotheses

Any real inner product space.

### `PhyslibColdAtoms.Scattering.vectorCHSH`

`S` for four vectors, two for each atom.

```lean
def PhyslibColdAtoms.Scattering.vectorCHSH.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (u₀ u₁ v₀ v₁ : V) : ℝ
```

Definition:

```lean
noncomputable def vectorCHSH (u₀ u₁ v₀ v₁ : V) : ℝ := ⟪u₀, v₀⟫_ℝ + ⟪u₀, v₁⟫_ℝ + ⟪u₁, v₀⟫_ℝ - ⟪u₁, v₁⟫_ℝ
```

### `PhyslibColdAtoms.Scattering.vectorLoss`

What the four vectors lack in length, and how far they are from the best directions.

```lean
def PhyslibColdAtoms.Scattering.vectorLoss.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (T : ℝ) (u₀ u₁ v₀ v₁ : V) : ℝ
```

Definition:

```lean
noncomputable def vectorLoss (T : ℝ) (u₀ u₁ v₀ v₁ : V) : ℝ :=
  ‖u₀ - (√2)⁻¹ • (v₀ + v₁)‖ ^ 2 + ‖u₁ - (√2)⁻¹ • (v₀ - v₁)‖ ^ 2 + ((T - ‖u₀‖ ^ 2) + (T - ‖u₁‖ ^ 2) + (T - ‖v₀‖ ^ 2) + (T - ‖v₁‖ ^ 2))
```

### `PhyslibColdAtoms.Scattering.vectorCHSH_identity`

**`S` lacks a sum of squares** to its maximum.

```lean
theorem PhyslibColdAtoms.Scattering.vectorCHSH_identity.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] (T : ℝ) (u₀ u₁ v₀ v₁ : V) :
  √2 * (2 * √2 * T - PhyslibColdAtoms.Scattering.vectorCHSH u₀ u₁ v₀ v₁) =
    PhyslibColdAtoms.Scattering.vectorLoss T u₀ u₁ v₀ v₁
```

### `PhyslibColdAtoms.Scattering.inner_ge_of_vectorCHSH`

When `S` is near its maximum, `⟪u₀, v₀⟫` is positive. It can be zero only up to `S = (3√3/2) T`.

```lean
theorem PhyslibColdAtoms.Scattering.inner_ge_of_vectorCHSH.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {T : ℝ} {u₀ u₁ v₀ v₁ : V} (h₁ : ‖u₀‖ ^ 2 ≤ T) (h₂ : ‖u₁‖ ^ 2 ≤ T)
  (h₃ : ‖v₀‖ ^ 2 ≤ T) (h₄ : ‖v₁‖ ^ 2 ≤ T) :
  2 * (PhyslibColdAtoms.Scattering.vectorCHSH u₀ u₁ v₀ v₁ - 3 * √3 / 2 * T) ≤ inner ℝ u₀ v₀
```

Hypotheses:

- `h₁ : ‖u₀‖ ^ 2 ≤ T`
- `h₂ : ‖u₁‖ ^ 2 ≤ T`
- `h₃ : ‖v₀‖ ^ 2 ≤ T`
- `h₄ : ‖v₁‖ ^ 2 ≤ T`

### `PhyslibColdAtoms.Scattering.vectorCHSH_loss_le`

**Vectors that are off by at most `d` lose at most of the order `d²`.** `g₀`, `g₁`, `h₀`, `h₁` reach almost the maximum, and `u₀`, `u₁`, `v₀`, `v₁` are near them, up to `2 Z √T` and what the first four lack in
length. The loss is at most `7δ/8` for `Z² ≤ δ/48`, so it is of the second order in `Z`.

```lean
theorem PhyslibColdAtoms.Scattering.vectorCHSH_loss_le.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {T Z «δ» η : ℝ} (T0 : 0 ≤ T) (Z0 : 0 ≤ Z) (hZ : Z ^ 2 ≤ «δ» / 48)
  (hη : η ≤ «δ» / 5000) {g₀ g₁ h₀ h₁ u₀ u₁ v₀ v₁ : V}
  (best : (2 * √2 - η) * T ≤ PhyslibColdAtoms.Scattering.vectorCHSH g₀ g₁ h₀ h₁) (n₁ : ‖g₀‖ ^ 2 ≤ T)
  (n₂ : ‖g₁‖ ^ 2 ≤ T) (n₃ : ‖h₀‖ ^ 2 ≤ T) (n₄ : ‖h₁‖ ^ 2 ≤ T)
  (c₁ : ‖u₀ - g₀‖ ≤ √(T - ‖g₀‖ ^ 2) + 2 * Z * √T) (c₂ : ‖u₁ - g₁‖ ≤ √(T - ‖g₁‖ ^ 2) + 2 * Z * √T)
  (c₃ : ‖v₀ - h₀‖ ≤ √(T - ‖h₀‖ ^ 2) + 2 * Z * √T) (c₄ : ‖v₁ - h₁‖ ≤ √(T - ‖h₁‖ ^ 2) + 2 * Z * √T)
  (l₁ : T - ‖u₀‖ ^ 2 ≤ Z ^ 2 * T) (l₂ : T - ‖u₁‖ ^ 2 ≤ Z ^ 2 * T) (l₃ : T - ‖v₀‖ ^ 2 ≤ Z ^ 2 * T)
  (l₄ : T - ‖v₁‖ ^ 2 ≤ Z ^ 2 * T) :
  (2 * √2 - 7 / 8 * «δ») * T ≤ PhyslibColdAtoms.Scattering.vectorCHSH u₀ u₁ v₀ v₁
```

Hypotheses:

- `T0 : 0 ≤ T`
- `Z0 : 0 ≤ Z`
- `hZ : Z ^ 2 ≤ «δ» / 48`
- `hη : η ≤ «δ» / 5000`
- `best : (2 * √2 - η) * T ≤ PhyslibColdAtoms.Scattering.vectorCHSH g₀ g₁ h₀ h₁`
- `n₁ : ‖g₀‖ ^ 2 ≤ T`
- `n₂ : ‖g₁‖ ^ 2 ≤ T`
- `n₃ : ‖h₀‖ ^ 2 ≤ T`
- `n₄ : ‖h₁‖ ^ 2 ≤ T`
- `c₁ : ‖u₀ - g₀‖ ≤ √(T - ‖g₀‖ ^ 2) + 2 * Z * √T`
- `c₂ : ‖u₁ - g₁‖ ≤ √(T - ‖g₁‖ ^ 2) + 2 * Z * √T`
- `c₃ : ‖v₀ - h₀‖ ≤ √(T - ‖h₀‖ ^ 2) + 2 * Z * √T`
- `c₄ : ‖v₁ - h₁‖ ≤ √(T - ‖h₁‖ ^ 2) + 2 * Z * √T`
- `l₁ : T - ‖u₀‖ ^ 2 ≤ Z ^ 2 * T`
- `l₂ : T - ‖u₁‖ ^ 2 ≤ Z ^ 2 * T`
- `l₃ : T - ‖v₀‖ ^ 2 ≤ Z ^ 2 * T`
- `l₄ : T - ‖v₁‖ ^ 2 ≤ Z ^ 2 * T`

### `PhyslibColdAtoms.Scattering.signs_of_vectorCHSH`

Near the maximum all four correlations have the right sign.

```lean
theorem PhyslibColdAtoms.Scattering.signs_of_vectorCHSH.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {T c : ℝ} {u₀ u₁ v₀ v₁ : V} (h₁ : ‖u₀‖ ^ 2 ≤ T) (h₂ : ‖u₁‖ ^ 2 ≤ T)
  (h₃ : ‖v₀‖ ^ 2 ≤ T) (h₄ : ‖v₁‖ ^ 2 ≤ T)
  (h : c ≤ 2 * (PhyslibColdAtoms.Scattering.vectorCHSH u₀ u₁ v₀ v₁ - 3 * √3 / 2 * T)) :
  c ≤ inner ℝ u₀ v₀ ∧ c ≤ inner ℝ u₀ v₁ ∧ c ≤ inner ℝ u₁ v₀ ∧ c ≤ -inner ℝ u₁ v₁
```

Hypotheses:

- `h₁ : ‖u₀‖ ^ 2 ≤ T`
- `h₂ : ‖u₁‖ ^ 2 ≤ T`
- `h₃ : ‖v₀‖ ^ 2 ≤ T`
- `h₄ : ‖v₁‖ ^ 2 ≤ T`
- `h : c ≤ 2 * (PhyslibColdAtoms.Scattering.vectorCHSH u₀ u₁ v₀ v₁ - 3 * √3 / 2 * T)`
