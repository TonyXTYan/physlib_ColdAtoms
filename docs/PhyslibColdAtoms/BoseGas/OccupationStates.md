# The sum over states of an ideal Bose gas is a product over its levels

Module `PhyslibColdAtoms.BoseGas.OccupationStates`, source [`PhyslibColdAtoms/BoseGas/OccupationStates.lean`](../../../PhyslibColdAtoms/BoseGas/OccupationStates.lean).

## Overview

A state of an ideal Bose gas is a set of occupation numbers `n : ι →₀ ℕ`, finitely many of them not
zero (`PhyslibColdAtoms.BoseGas.ManyBosons`). There may be infinitely many levels `ι`. With
`xᵢ = (εᵢ - μ)/kT > 0` the exponent `(E - μN)/kT` is `cost x n = ∑ nᵢ xᵢ`, and the state has weight
`e^{-cost x n}`.

The only condition for a finite sum over all states is that the Bose occupations `1/(e^{xᵢ} - 1)` of
the levels add up to a finite number. Everything about one level then follows from the weights
`e^{-k xᵢ}`, `k = 0, 1, 2, …`: these are derived here, not assumed.

## Key results

* `summable_weight` : the sum over states is finite.
* `hasProd_partitionSum` : it is `∏ᵢ (1 + 1/(e^{xᵢ} - 1)) = ∏ᵢ 1/(1 - e^{-xᵢ})`.
* `hasSum_one_level` : the mean of any function of `nᵢ` is its mean with the weights `e^{-k xᵢ}`.
* `levels_independent` : the occupations of different levels are independent.
* `hasSum_mean_cost` : the mean of `∑ nᵢ cᵢ` is `∑ cᵢ/(e^{xᵢ} - 1)`; with `c = 1` this is the number
  of atoms and with `c = ε` the energy.

### `PhyslibColdAtoms.cost`

`∑ᵢ nᵢ xᵢ`.

```lean
def PhyslibColdAtoms.cost.{u_1} {ι : Type u_1} (x : ι → ℝ) (n : ι →₀ ℕ) : ℝ
```

Definition:

```lean
noncomputable def cost (x : ι → ℝ) (n : ι →₀ ℕ) : ℝ := n.sum fun i k => (k : ℝ) * x i
```

### `PhyslibColdAtoms.cost_nonneg`

```lean
theorem PhyslibColdAtoms.cost_nonneg.{u_1} {ι : Type u_1} {x : ι → ℝ} (hx : ∀ (i : ι), 0 ≤ x i)
  (n : ι →₀ ℕ) : 0 ≤ PhyslibColdAtoms.cost x n
```

Hypotheses:

- `hx : ∀ (i : ι), 0 ≤ x i`

### `PhyslibColdAtoms.cost_eq_sum`

```lean
theorem PhyslibColdAtoms.cost_eq_sum.{u_1} {ι : Type u_1} (x : ι → ℝ) {n : ι →₀ ℕ} {s : Finset ι}
  (h : n.support ⊆ s) : PhyslibColdAtoms.cost x n = ∑ i ∈ s, ↑(n i) * x i
```

Hypotheses:

- `h : n.support ⊆ s`

### `PhyslibColdAtoms.cost_one`

```lean
theorem PhyslibColdAtoms.cost_one.{u_1} {ι : Type u_1} (n : ι →₀ ℕ) :
  PhyslibColdAtoms.cost (fun x => 1) n = ↑(PhyslibColdAtoms.totalNumber n)
```

### `PhyslibColdAtoms.cost_linear`

```lean
theorem PhyslibColdAtoms.cost_linear.{u_1} {ι : Type u_1} (a b : ℝ) (x y : ι → ℝ) (n : ι →₀ ℕ) :
  PhyslibColdAtoms.cost (fun i => a * x i + b * y i) n =
    a * PhyslibColdAtoms.cost x n + b * PhyslibColdAtoms.cost y n
```

## A. Finitely many levels

### `PhyslibColdAtoms.one_add_bose_eq_inv`

```lean
theorem PhyslibColdAtoms.one_add_bose_eq_inv {x : ℝ} (hx : 0 < x) :
  1 + PhyslibColdAtoms.bose x = (1 - Real.exp (-x))⁻¹
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibColdAtoms.hasSum_levels`

```lean
theorem PhyslibColdAtoms.hasSum_levels.{u_2} {κ : Type u_2} [Fintype κ] {x : κ → ℝ}
  (hx : ∀ (i : κ), 0 < x i) :
  HasSum (fun k => Real.exp (-∑ i, ↑(k i) * x i)) (∏ i, (1 + PhyslibColdAtoms.bose (x i)))
```

Hypotheses:

- `hx : ∀ (i : κ), 0 < x i`

## B. Splitting off finitely many levels

### `PhyslibColdAtoms.splitLevels`

A state is the occupation numbers of the levels in `s` together with those of the others.

```lean
def PhyslibColdAtoms.splitLevels.{u_1} {ι : Type u_1} (s : Finset ι) :
  (ι →₀ ℕ) ≃ (↥s → ℕ) × ({ i // i ∉ s } →₀ ℕ)
```

Definition:

```lean
noncomputable def splitLevels : (ι →₀ ℕ) ≃ (s → ℕ) × ({i // i ∉ s} →₀ ℕ) := by
  classical
  refine Equiv.ofBijective (fun n => (fun i => n i, n.subtypeDomain (· ∉ s))) ⟨?_, ?_⟩
  · intro n p h
    simp only [Prod.mk.injEq] at h
    ext i
    by_cases hi : i ∈ s
    · exact congrFun h.1 ⟨i, hi⟩
    · exact DFunLike.congr_fun h.2 ⟨i, hi⟩
  · rintro ⟨k, m⟩
    refine ⟨Finsupp.onFinset (s ∪ m.support.map (Function.Embedding.subtype _))
      (fun i => if h : i ∈ s then k ⟨i, h⟩ else m ⟨i, h⟩) fun i hi => ?_, ?_⟩
    · by_cases h : i ∈ s
      · exact mem_union_left _ h
      · rw [dite_eq_right h] at hi
        exact mem_union_right _ (mem_map.2 ⟨⟨i, h⟩, Finsupp.mem_support_iff.2 hi, rfl⟩)
    · refine Prod.ext (funext fun i => ?_) (Finsupp.ext fun i => ?_)
      · exact dite_eq_left i.2
      · exact dite_eq_right i.2
```

### `PhyslibColdAtoms.splitLevels_fst`

```lean
theorem PhyslibColdAtoms.splitLevels_fst.{u_1} {ι : Type u_1} (s : Finset ι) (n : ι →₀ ℕ) (i : ↥s) :
  ((PhyslibColdAtoms.splitLevels s) n).1 i = n ↑i
```

### `PhyslibColdAtoms.cost_split`

```lean
theorem PhyslibColdAtoms.cost_split.{u_1} {ι : Type u_1} (s : Finset ι) (x : ι → ℝ) (n : ι →₀ ℕ) :
  PhyslibColdAtoms.cost x n =
    ∑ i, ↑(((PhyslibColdAtoms.splitLevels s) n).1 i) * x ↑i +
      PhyslibColdAtoms.cost (fun i => x ↑i) ((PhyslibColdAtoms.splitLevels s) n).2
```

## C. The sum over all states is finite

### `PhyslibColdAtoms.prod_one_add_bose_le`

```lean
theorem PhyslibColdAtoms.prod_one_add_bose_le.{u_2} {κ : Type u_2} [Fintype κ] {x : κ → ℝ}
  (hx : ∀ (i : κ), 0 < x i) :
  ∏ i, (1 + PhyslibColdAtoms.bose (x i)) ≤ Real.exp (∑ i, PhyslibColdAtoms.bose (x i))
```

Hypotheses:

- `hx : ∀ (i : κ), 0 < x i`

### `PhyslibColdAtoms.sum_weight_le`

```lean
theorem PhyslibColdAtoms.sum_weight_le.{u_1} {ι : Type u_1} {x : ι → ℝ} (hx : ∀ (i : ι), 0 < x i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (x i)) (F : Finset (ι →₀ ℕ)) :
  ∑ n ∈ F, Real.exp (-PhyslibColdAtoms.cost x n) ≤
    Real.exp (∑' (i : ι), PhyslibColdAtoms.bose (x i))
```

Hypotheses:

- `hx : ∀ (i : ι), 0 < x i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (x i)`

### `PhyslibColdAtoms.summable_weight`

**The sum over states is finite** as soon as the Bose occupations have a finite sum.

```lean
theorem PhyslibColdAtoms.summable_weight.{u_1} {ι : Type u_1} {x : ι → ℝ} (hx : ∀ (i : ι), 0 < x i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (x i)) :
  Summable fun n => Real.exp (-PhyslibColdAtoms.cost x n)
```

Hypotheses:

- `hx : ∀ (i : ι), 0 < x i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (x i)`

### `PhyslibColdAtoms.partitionSum_le`

```lean
theorem PhyslibColdAtoms.partitionSum_le.{u_1} {ι : Type u_1} {x : ι → ℝ} (hx : ∀ (i : ι), 0 < x i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (x i)) :
  PhyslibStatisticalMechanics.partitionSum (PhyslibColdAtoms.cost x) ≤
    Real.exp (∑' (i : ι), PhyslibColdAtoms.bose (x i))
```

Hypotheses:

- `hx : ∀ (i : ι), 0 < x i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (x i)`

### `PhyslibColdAtoms.one_le_partitionSum`

```lean
theorem PhyslibColdAtoms.one_le_partitionSum.{u_1} {ι : Type u_1} {x : ι → ℝ} (hx : ∀ (i : ι), 0 < x i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (x i)) :
  1 ≤ PhyslibStatisticalMechanics.partitionSum (PhyslibColdAtoms.cost x)
```

Hypotheses:

- `hx : ∀ (i : ι), 0 < x i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (x i)`

## D. Averages over some of the levels

### `PhyslibColdAtoms.hasSum_split`

**Averages over the levels in `s`** separate from the sum over the others.

```lean
theorem PhyslibColdAtoms.hasSum_split.{u_1} {ι : Type u_1} {x : ι → ℝ} (hx : ∀ (i : ι), 0 < x i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (x i)) (s : Finset ι) {G : (↥s → ℕ) → ℝ} {a : ℝ}
  (hG : HasSum (fun k => G k * Real.exp (-∑ i, ↑(k i) * x ↑i)) a) :
  HasSum (fun n => (G fun i => n ↑i) * Real.exp (-PhyslibColdAtoms.cost x n))
    (a * PhyslibStatisticalMechanics.partitionSum (PhyslibColdAtoms.cost fun i => x ↑i))
```

Hypotheses:

- `hx : ∀ (i : ι), 0 < x i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (x i)`
- `hG : HasSum (fun k => G k * Real.exp (-∑ i, ↑(k i) * x ↑i)) a`

### `PhyslibColdAtoms.partitionSum_split`

```lean
theorem PhyslibColdAtoms.partitionSum_split.{u_1} {ι : Type u_1} {x : ι → ℝ} (hx : ∀ (i : ι), 0 < x i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (x i)) (s : Finset ι) :
  PhyslibStatisticalMechanics.partitionSum (PhyslibColdAtoms.cost x) =
    (∏ i ∈ s, (1 + PhyslibColdAtoms.bose (x i))) *
      PhyslibStatisticalMechanics.partitionSum (PhyslibColdAtoms.cost fun i => x ↑i)
```

Hypotheses:

- `hx : ∀ (i : ι), 0 < x i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (x i)`

### `PhyslibColdAtoms.hasProd_partitionSum`

**The sum over states is a product over levels**, `∏ᵢ (1 + 1/(e^{xᵢ} - 1)) = ∏ᵢ 1/(1 - e^{-xᵢ})`,
also for infinitely many levels.

```lean
theorem PhyslibColdAtoms.hasProd_partitionSum.{u_1} {ι : Type u_1} {x : ι → ℝ} (hx : ∀ (i : ι), 0 < x i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (x i)) :
  HasProd (fun i => 1 + PhyslibColdAtoms.bose (x i))
    (PhyslibStatisticalMechanics.partitionSum (PhyslibColdAtoms.cost x))
```

Hypotheses:

- `hx : ∀ (i : ι), 0 < x i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (x i)`

### `PhyslibColdAtoms.hasSum_gibbs_split`

Averages with the normalised weights, over the levels in `s`.

```lean
theorem PhyslibColdAtoms.hasSum_gibbs_split.{u_1} {ι : Type u_1} {x : ι → ℝ} (hx : ∀ (i : ι), 0 < x i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (x i)) (s : Finset ι) {G : (↥s → ℕ) → ℝ} {a : ℝ}
  (hG : HasSum (fun k => G k * Real.exp (-∑ i, ↑(k i) * x ↑i)) a) :
  HasSum (fun n => PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost x) n * G fun i => n ↑i)
    (a / ∏ i ∈ s, (1 + PhyslibColdAtoms.bose (x i)))
```

Hypotheses:

- `hx : ∀ (i : ι), 0 < x i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (x i)`
- `hG : HasSum (fun k => G k * Real.exp (-∑ i, ↑(k i) * x ↑i)) a`

### `PhyslibColdAtoms.levels_independent`

**The occupations of different levels are independent**, and level `i` holds `k` atoms with
probability `(1 - e^{-xᵢ}) e^{-k xᵢ}`.

```lean
theorem PhyslibColdAtoms.levels_independent.{u_1} {ι : Type u_1} {x : ι → ℝ} (hx : ∀ (i : ι), 0 < x i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (x i)) (s : Finset ι) (k : ι → ℕ)
  [DecidablePred fun n => ∀ i ∈ s, n i = k i] :
  (∑' (n : ι →₀ ℕ),
      if ∀ i ∈ s, n i = k i then PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost x) n
      else 0) =
    ∏ i ∈ s, (1 - Real.exp (-x i)) * Real.exp (-(↑(k i) * x i))
```

Hypotheses:

- `hx : ∀ (i : ι), 0 < x i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (x i)`

### `PhyslibColdAtoms.hasSum_one_level`

**One level.** The mean of any function of the number of atoms in level `i` is its mean with the
weights `e^{-k xᵢ}`, `k = 0, 1, 2, …`.

```lean
theorem PhyslibColdAtoms.hasSum_one_level.{u_1} {ι : Type u_1} {x : ι → ℝ} (hx : ∀ (i : ι), 0 < x i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (x i)) (i : ι) {G : ℕ → ℝ}
  (hG : Summable fun k => G k * Real.exp (-(↑k * x i))) :
  HasSum (fun n => PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost x) n * G (n i))
    ((∑' (k : ℕ), G k * Real.exp (-(↑k * x i))) / ∑' (k : ℕ), Real.exp (-(↑k * x i)))
```

Hypotheses:

- `hx : ∀ (i : ι), 0 < x i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (x i)`
- `hG : Summable fun k => G k * Real.exp (-(↑k * x i))`

### `PhyslibColdAtoms.summable_mul_weight`

```lean
theorem PhyslibColdAtoms.summable_mul_weight {y : ℝ} (hy : 0 < y) :
  Summable fun k => ↑k * Real.exp (-(↑k * y))
```

Hypotheses:

- `hy : 0 < y`

### `PhyslibColdAtoms.hasSum_mean_occupation`

**Bose occupation**, from the sum over all states of the gas: `⟨nᵢ⟩ = 1/(e^{xᵢ} - 1)`.

```lean
theorem PhyslibColdAtoms.hasSum_mean_occupation.{u_1} {ι : Type u_1} {x : ι → ℝ} (hx : ∀ (i : ι), 0 < x i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (x i)) (i : ι) :
  HasSum (fun n => PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost x) n * ↑(n i))
    (PhyslibColdAtoms.bose (x i))
```

Hypotheses:

- `hx : ∀ (i : ι), 0 < x i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (x i)`

### `PhyslibColdAtoms.hasSum_mean_cost`

**Mean of `∑ᵢ nᵢ cᵢ`** for `c ≥ 0`: the sum of `cᵢ/(e^{xᵢ} - 1)` over all levels.

```lean
theorem PhyslibColdAtoms.hasSum_mean_cost.{u_1} {ι : Type u_1} {x : ι → ℝ} (hx : ∀ (i : ι), 0 < x i)
  (hb : Summable fun i => PhyslibColdAtoms.bose (x i)) {c : ι → ℝ} (hc : ∀ (i : ι), 0 ≤ c i)
  (hcb : Summable fun i => c i * PhyslibColdAtoms.bose (x i)) :
  HasSum
    (fun n =>
      PhyslibStatisticalMechanics.gibbs (PhyslibColdAtoms.cost x) n * PhyslibColdAtoms.cost c n)
    (∑' (i : ι), c i * PhyslibColdAtoms.bose (x i))
```

Hypotheses:

- `hx : ∀ (i : ι), 0 < x i`
- `hb : Summable fun i => PhyslibColdAtoms.bose (x i)`
- `hc : ∀ (i : ι), 0 ≤ c i`
- `hcb : Summable fun i => c i * PhyslibColdAtoms.bose (x i)`
