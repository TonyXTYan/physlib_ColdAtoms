# Gibbs weights have the largest entropy

Module `PhyslibColdAtoms.BoseGas.MaximumEntropy`, source [`PhyslibColdAtoms/BoseGas/MaximumEntropy.lean`](../../../PhyslibColdAtoms/BoseGas/MaximumEntropy.lean).

## Overview

A system has finitely or infinitely many states `s`, and a quantity `X s`. Among all probability
distributions `q` with the same mean of `X`, the weights `e^{-X s}/Z` have the largest entropy
`-∑ q log q`, and no other distribution reaches it. With `X = (E - μN)/kT` these are the grand
canonical weights, and `X` has the same mean whenever `E` and `N` do.

The set of states may be infinite. No assumption is made that the entropy of `q` is finite: this is
part of the result.

## Key results

* `gibbs`, `isProb_gibbs` : the weights `e^{-X}/Z`.
* `entropy_gibbs` : their entropy is `⟨X⟩ + log Z`.
* `summable_entropy`, `entropy_le_gibbs` : any `q` with `⟨X⟩_q ≤ ⟨X⟩` has finite entropy, at most this.
* `eq_gibbs_of_entropy_ge` : equality only for the Gibbs weights.

### `PhyslibColdAtoms.IsProb`

A probability distribution on the states `S`.

```lean
structure PhyslibColdAtoms.IsProb.{u_1} {S : Type u_1} (q : S → ℝ) : Prop
```

Definition:

```lean
structure IsProb (q : S → ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ q s
  hasSum : HasSum q 1
```

### `PhyslibColdAtoms.IsProb.le_one`

```lean
theorem PhyslibColdAtoms.IsProb.le_one.{u_1} {S : Type u_1} {q : S → ℝ} (h : PhyslibColdAtoms.IsProb q)
  (s : S) : q s ≤ 1
```

Hypotheses:

- `h : PhyslibColdAtoms.IsProb q`

### `PhyslibColdAtoms.entropy`

Entropy `-∑ q log q`, in units of `k_B`.

```lean
def PhyslibColdAtoms.entropy.{u_1} {S : Type u_1} (q : S → ℝ) : ℝ
```

Definition:

```lean
noncomputable def entropy (q : S → ℝ) : ℝ := ∑' s, negMulLog (q s)
```

### `PhyslibColdAtoms.partitionSum`

`Z = ∑ e^{-X}`.

```lean
def PhyslibColdAtoms.partitionSum.{u_1} {S : Type u_1} (X : S → ℝ) : ℝ
```

Definition:

```lean
noncomputable def partitionSum (X : S → ℝ) : ℝ := ∑' s, exp (-X s)
```

### `PhyslibColdAtoms.gibbs`

The weights `e^{-X}/Z`.

```lean
def PhyslibColdAtoms.gibbs.{u_1} {S : Type u_1} (X : S → ℝ) (s : S) : ℝ
```

Definition:

```lean
noncomputable def gibbs (X : S → ℝ) (s : S) : ℝ := exp (-X s) / partitionSum X
```

### `PhyslibColdAtoms.partitionSum_pos`

```lean
theorem PhyslibColdAtoms.partitionSum_pos.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) : 0 < PhyslibColdAtoms.partitionSum X
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`

### `PhyslibColdAtoms.gibbs_pos`

```lean
theorem PhyslibColdAtoms.gibbs_pos.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) (s : S) : 0 < PhyslibColdAtoms.gibbs X s
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`

### `PhyslibColdAtoms.isProb_gibbs`

```lean
theorem PhyslibColdAtoms.isProb_gibbs.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) : PhyslibColdAtoms.IsProb (PhyslibColdAtoms.gibbs X)
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`

### `PhyslibColdAtoms.log_gibbs`

```lean
theorem PhyslibColdAtoms.log_gibbs.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) (s : S) :
  Real.log (PhyslibColdAtoms.gibbs X s) = -X s - Real.log (PhyslibColdAtoms.partitionSum X)
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`

### `PhyslibColdAtoms.hasSum_entropy_gibbs`

**Entropy of the Gibbs weights**: `⟨X⟩ + log Z`.

```lean
theorem PhyslibColdAtoms.hasSum_entropy_gibbs.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s))
  (hX : Summable fun s => PhyslibColdAtoms.gibbs X s * X s) :
  HasSum (fun s => (PhyslibColdAtoms.gibbs X s).negMulLog)
    (∑' (s : S), PhyslibColdAtoms.gibbs X s * X s + Real.log (PhyslibColdAtoms.partitionSum X))
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hX : Summable fun s => PhyslibColdAtoms.gibbs X s * X s`

### `PhyslibColdAtoms.entropy_gibbs`

```lean
theorem PhyslibColdAtoms.entropy_gibbs.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s))
  (hX : Summable fun s => PhyslibColdAtoms.gibbs X s * X s) :
  PhyslibColdAtoms.entropy (PhyslibColdAtoms.gibbs X) =
    ∑' (s : S), PhyslibColdAtoms.gibbs X s * X s + Real.log (PhyslibColdAtoms.partitionSum X)
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hX : Summable fun s => PhyslibColdAtoms.gibbs X s * X s`

### `PhyslibColdAtoms.negMulLog_le`

The step behind the maximum: `-q log q ≤ q (X + log Z) + (p - q)`, with `p` the Gibbs weight.

```lean
theorem PhyslibColdAtoms.negMulLog_le.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) {q : ℝ} (hq : 0 ≤ q) (s : S) :
  q.negMulLog ≤
    q * X s + q * Real.log (PhyslibColdAtoms.partitionSum X) + (PhyslibColdAtoms.gibbs X s - q)
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hq : 0 ≤ q`

### `PhyslibColdAtoms.eq_of_negMulLog_eq`

Equality in the last step only if `q = p`.

```lean
theorem PhyslibColdAtoms.eq_of_negMulLog_eq.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) {q : ℝ} (hq : 0 ≤ q) (s : S)
  (h :
    q.negMulLog =
      q * X s + q * Real.log (PhyslibColdAtoms.partitionSum X) + (PhyslibColdAtoms.gibbs X s - q)) :
  q = PhyslibColdAtoms.gibbs X s
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hq : 0 ≤ q`
- `h : q.negMulLog = q * X s + q * Real.log (PhyslibColdAtoms.partitionSum X) + (PhyslibColdAtoms.gibbs X s - q)`

### `PhyslibColdAtoms.summable_entropy`

A distribution with a finite mean of `X` has a finite entropy.

```lean
theorem PhyslibColdAtoms.summable_entropy.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) {q : S → ℝ} (hq : PhyslibColdAtoms.IsProb q)
  (hqX : Summable fun s => q s * X s) : Summable fun s => (q s).negMulLog
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hq : PhyslibColdAtoms.IsProb q`
- `hqX : Summable fun s => q s * X s`

### `PhyslibColdAtoms.entropy_le_gibbs`

**Maximum entropy.** Any distribution whose mean of `X` is not larger than that of the Gibbs
weights has at most their entropy.

```lean
theorem PhyslibColdAtoms.entropy_le_gibbs.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) (hX : Summable fun s => PhyslibColdAtoms.gibbs X s * X s)
  {q : S → ℝ} (hq : PhyslibColdAtoms.IsProb q) (hqX : Summable fun s => q s * X s)
  (hm : ∑' (s : S), q s * X s ≤ ∑' (s : S), PhyslibColdAtoms.gibbs X s * X s) :
  PhyslibColdAtoms.entropy q ≤ PhyslibColdAtoms.entropy (PhyslibColdAtoms.gibbs X)
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hX : Summable fun s => PhyslibColdAtoms.gibbs X s * X s`
- `hq : PhyslibColdAtoms.IsProb q`
- `hqX : Summable fun s => q s * X s`
- `hm : ∑' (s : S), q s * X s ≤ ∑' (s : S), PhyslibColdAtoms.gibbs X s * X s`

### `PhyslibColdAtoms.eq_gibbs_of_entropy_ge`

**The Gibbs weights are the only maximum.**

```lean
theorem PhyslibColdAtoms.eq_gibbs_of_entropy_ge.{u_1} {S : Type u_1} {X : S → ℝ} [Nonempty S]
  (hZ : Summable fun s => Real.exp (-X s)) (hX : Summable fun s => PhyslibColdAtoms.gibbs X s * X s)
  {q : S → ℝ} (hq : PhyslibColdAtoms.IsProb q) (hqX : Summable fun s => q s * X s)
  (hm : ∑' (s : S), q s * X s ≤ ∑' (s : S), PhyslibColdAtoms.gibbs X s * X s)
  (hS : PhyslibColdAtoms.entropy (PhyslibColdAtoms.gibbs X) ≤ PhyslibColdAtoms.entropy q) :
  q = PhyslibColdAtoms.gibbs X
```

Hypotheses:

- `[Nonempty S]`
- `hZ : Summable fun s => Real.exp (-X s)`
- `hX : Summable fun s => PhyslibColdAtoms.gibbs X s * X s`
- `hq : PhyslibColdAtoms.IsProb q`
- `hqX : Summable fun s => q s * X s`
- `hm : ∑' (s : S), q s * X s ≤ ∑' (s : S), PhyslibColdAtoms.gibbs X s * X s`
- `hS : PhyslibColdAtoms.entropy (PhyslibColdAtoms.gibbs X) ≤ PhyslibColdAtoms.entropy q`
