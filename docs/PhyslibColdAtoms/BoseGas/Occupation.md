# Occupation of one level by bosons

Module `PhyslibColdAtoms.BoseGas.Occupation`, source [`PhyslibColdAtoms/BoseGas/Occupation.lean`](../../../PhyslibColdAtoms/BoseGas/Occupation.lean).

## Overview

`bose x = 1 / (eˣ - 1)` is the mean number of bosons in a level, with `x = (E - μ) / kT > 0`.
It is derived here for one level from the grand canonical weights `e^{-nx}`, `n = 0, 1, 2, …`. These
weights are themselves derived in `PhyslibColdAtoms.BoseGas.GrandCanonical`, from the states of many
identical bosons and the largest entropy at given mean energy and number of atoms.

## Key results

* `mean_occupation`, `variance_occupation` : for the weights `e^{-nx}` the mean is `bose x` and the
  variance is `bose x (1 + bose x)`.
* `exp_neg_lt_bose`, `tendsto_bose_mul_exp` : few atoms per level, `bose x ≈ e^{-x}`.
* `bose_lt_inv`, `inv_sub_half_lt_bose`, `tendsto_mul_bose` : many atoms per level, `bose x ≈ 1/x`.
* `detailed_balance` : two-body collisions `1 + 2 ⇄ 3 + 4` that conserve energy balance, when the
  rate into a level carries the factor `1 + n`.
* `eq_bose_of_balance` : the converse. A continuous positive occupation that balances every such
  collision is `bose (βE - α)` for some `β` and `α`.

### `PhyslibColdAtoms.hasSum_of_eq`

```lean
theorem PhyslibColdAtoms.hasSum_of_eq.{u_1} {β : Type u_1} {f g : β → ℝ} {a : ℝ} (h : HasSum f a)
  (e : ∀ (n : β), g n = f n) : HasSum g a
```

Hypotheses:

- `h : HasSum f a`
- `e : ∀ (n : β), g n = f n`

### `PhyslibColdAtoms.bose`

Bose occupation `1 / (eˣ - 1)`, with `x = (E - μ) / kT`.

```lean
def PhyslibColdAtoms.bose (x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def bose (x : ℝ) : ℝ := 1 / (exp x - 1)
```

### `PhyslibColdAtoms.exp_sub_one_pos`

```lean
theorem PhyslibColdAtoms.exp_sub_one_pos {x : ℝ} (hx : 0 < x) : 0 < Real.exp x - 1
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.bose_pos`

```lean
theorem PhyslibColdAtoms.bose_pos {x : ℝ} (hx : 0 < x) : 0 < PhyslibColdAtoms.bose x
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.bose_lt_bose`

Higher levels hold fewer atoms.

```lean
theorem PhyslibColdAtoms.bose_lt_bose {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
  PhyslibColdAtoms.bose y < PhyslibColdAtoms.bose x
```

Hypotheses:

- `hx : 0 < x`
- `hxy : x < y`

### `PhyslibColdAtoms.one_add_bose`

```lean
theorem PhyslibColdAtoms.one_add_bose {x : ℝ} (hx : 0 < x) :
  1 + PhyslibColdAtoms.bose x = Real.exp x * PhyslibColdAtoms.bose x
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.bose_div_one_add`

`n / (1 + n) = e^{-x}`.

```lean
theorem PhyslibColdAtoms.bose_div_one_add {x : ℝ} (hx : 0 < x) :
  PhyslibColdAtoms.bose x / (1 + PhyslibColdAtoms.bose x) = Real.exp (-x)
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.bose_eq`

In terms of `q = e^{-x}`.

```lean
theorem PhyslibColdAtoms.bose_eq (x : ℝ) : PhyslibColdAtoms.bose x = Real.exp (-x) / (1 - Real.exp (-x))
```

## A. The grand canonical weights

### `PhyslibColdAtoms.hasSum_weight`

The weights `e^{-nx}` add up to `1 + bose x`.

```lean
theorem PhyslibColdAtoms.hasSum_weight {x : ℝ} (hx : 0 < x) :
  HasSum (fun n => Real.exp (-(↑n * x))) (1 + PhyslibColdAtoms.bose x)
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.mean_occupation`

**Mean number in the level**, for the weights `e^{-nx}`.

```lean
theorem PhyslibColdAtoms.mean_occupation {x : ℝ} (hx : 0 < x) :
  (∑' (n : ℕ), ↑n * Real.exp (-(↑n * x))) / ∑' (n : ℕ), Real.exp (-(↑n * x)) =
    PhyslibColdAtoms.bose x
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.variance_occupation`

**Fluctuations**: `⟨(n - n̄)²⟩ = n̄ (1 + n̄)`, larger than the `n̄` of independent particles.

```lean
theorem PhyslibColdAtoms.variance_occupation {x : ℝ} (hx : 0 < x) :
  (∑' (n : ℕ), (↑n - PhyslibColdAtoms.bose x) ^ 2 * Real.exp (-(↑n * x))) /
      ∑' (n : ℕ), Real.exp (-(↑n * x)) =
    PhyslibColdAtoms.bose x * (1 + PhyslibColdAtoms.bose x)
```

Hypotheses:

- `hx : 0 < x`

## B. Few and many atoms per level

### `PhyslibColdAtoms.exp_neg_lt_bose`

The Boltzmann factor is always below the Bose occupation.

```lean
theorem PhyslibColdAtoms.exp_neg_lt_bose {x : ℝ} (hx : 0 < x) : Real.exp (-x) < PhyslibColdAtoms.bose x
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.tendsto_bose_mul_exp`

**Few atoms per level**: `bose x / e^{-x} → 1` far above the chemical potential.

```lean
theorem PhyslibColdAtoms.tendsto_bose_mul_exp :
  Filter.Tendsto (fun x => PhyslibColdAtoms.bose x * Real.exp x) Filter.atTop (nhds 1)
```

### `PhyslibColdAtoms.bose_lt_inv`

The classical value `kT / (E - μ)` is an upper bound.

```lean
theorem PhyslibColdAtoms.bose_lt_inv {x : ℝ} (hx : 0 < x) : PhyslibColdAtoms.bose x < 1 / x
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.inv_sub_half_lt_bose`

Next order for many atoms: `1/x - 1/2 < bose x`.

```lean
theorem PhyslibColdAtoms.inv_sub_half_lt_bose {x : ℝ} (hx : 0 < x) : 1 / x - 1 / 2 < PhyslibColdAtoms.bose x
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.tendsto_mul_bose`

**Many atoms per level**: `x · bose x → 1`, so `n ≈ kT / (E - μ)`.

```lean
theorem PhyslibColdAtoms.tendsto_mul_bose :
  Filter.Tendsto (fun x => x * PhyslibColdAtoms.bose x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)
```

### `PhyslibColdAtoms.tendsto_bose_atTop`

The occupation has no bound as the chemical potential reaches the level.

```lean
theorem PhyslibColdAtoms.tendsto_bose_atTop :
  Filter.Tendsto PhyslibColdAtoms.bose (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
```

## C. Collisions

### `PhyslibColdAtoms.detailed_balance`

**Detailed balance.** With bosonic enhancement `1 + n` of the final levels, the collisions
`1 + 2 → 3 + 4` and `3 + 4 → 1 + 2` run at the same rate if energy is conserved.

```lean
theorem PhyslibColdAtoms.detailed_balance {x₁ x₂ x₃ x₄ : ℝ} (h₁ : 0 < x₁) (h₂ : 0 < x₂) (h₃ : 0 < x₃)
  (h₄ : 0 < x₄) (h : x₁ + x₂ = x₃ + x₄) :
  PhyslibColdAtoms.bose x₁ * PhyslibColdAtoms.bose x₂ * (1 + PhyslibColdAtoms.bose x₃) *
      (1 + PhyslibColdAtoms.bose x₄) =
    PhyslibColdAtoms.bose x₃ * PhyslibColdAtoms.bose x₄ * (1 + PhyslibColdAtoms.bose x₁) *
      (1 + PhyslibColdAtoms.bose x₂)
```

Hypotheses:

- `h₁ : 0 < x₁`
- `h₂ : 0 < x₂`
- `h₃ : 0 < x₃`
- `h₄ : 0 < x₄`
- `h : x₁ + x₂ = x₃ + x₄`

### `PhyslibColdAtoms.eq_bose_of_balance`

**Only the Bose occupation is steady.** Let `n(E) > 0` be continuous for `E ≥ 0` and balance
every collision with `E₁ + E₂ = E₃ + E₄`. Then `n(E) = 1 / (e^{βE - α} - 1)` for some `β` and `α`,
and `βE - α > 0`.

```lean
theorem PhyslibColdAtoms.eq_bose_of_balance {n : ℝ → ℝ} (hn : ∀ (E : ℝ), 0 ≤ E → 0 < n E)
  (hc : ContinuousOn n (Set.Ici 0))
  (hb :
    ∀ (E₁ E₂ E₃ E₄ : ℝ),
      0 ≤ E₁ →
        0 ≤ E₂ →
          0 ≤ E₃ →
            0 ≤ E₄ →
              E₁ + E₂ = E₃ + E₄ →
                n E₁ * n E₂ * (1 + n E₃) * (1 + n E₄) = n E₃ * n E₄ * (1 + n E₁) * (1 + n E₂)) :
  ∃ β α, ∀ (E : ℝ), 0 ≤ E → 0 < β * E - α ∧ n E = PhyslibColdAtoms.bose (β * E - α)
```

Hypotheses:

- `hn : ∀ (E : ℝ), 0 ≤ E → 0 < n E`
- `hc : ContinuousOn n (Set.Ici 0)`
- `hb : ∀ (E₁ E₂ E₃ E₄ : ℝ), 0 ≤ E₁ → 0 ≤ E₂ → 0 ≤ E₃ → 0 ≤ E₄ → E₁ + E₂ = E₃ + E₄ → n E₁ * n E₂ * (1 + n E₃) * (1 + n E₄) = n E₃ * n E₄ * (1 + n E₁) * (1 + n E₂)`
