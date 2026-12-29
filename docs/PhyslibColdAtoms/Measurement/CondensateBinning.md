# Binary measurements from full spin counts

Module `PhyslibColdAtoms.Measurement.CondensateBinning`, source [`PhyslibColdAtoms/Measurement/CondensateBinning.lean`](../../../PhyslibColdAtoms/Measurement/CondensateBinning.lean).

## Overview

For the two-branch condensate source, the conditional distribution
of counts given the parities is local. Each station independently
draws a binomial count of the indicated parity. Thus every local
binary response to the count can also be implemented on parity alone.

## Key results

* `recover_counts` reconstructs the complete count distribution.
* `binned_eq` represents any stochastic count binning by two binary
  channels on the parity table.
* `binned_corr` gives the correlation after these channels.

The responses may depend on the local setting. They retain every
trial and act independently conditional on the two counts and settings.

### `PhyslibColdAtoms.CondensateBell.draw`

Binomial draw restricted to a given parity.

```lean
def PhyslibColdAtoms.CondensateBell.draw (N : ℕ) (r : Bool) (k : ℕ) : ℝ
```

Definition:

```lean
def draw (N : ℕ) (r : Bool) (k : ℕ) : ℝ := 2 * (if parity k = r then weight N k else 0)
```

### `PhyslibColdAtoms.CondensateBell.draw_nonneg`

```lean
theorem PhyslibColdAtoms.CondensateBell.draw_nonneg (N : ℕ) (r : Bool) (k : ℕ) :
  0 ≤ PhyslibColdAtoms.CondensateBell.draw N r k
```

### `PhyslibColdAtoms.CondensateBell.draw_total`

```lean
theorem PhyslibColdAtoms.CondensateBell.draw_total {N : ℕ} (hN : 0 < N) (r : Bool) :
  ∑ k ∈ Finset.range (N + 1), PhyslibColdAtoms.CondensateBell.draw N r k = 1
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibColdAtoms.CondensateBell.recover_counts`

Local draws recover the full count law, including zero-probability cells.

```lean
theorem PhyslibColdAtoms.CondensateBell.recover_counts {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (V φ : ℝ)
  (α β : Bool → ℝ) (x y : Bool) (k l : ℕ) :
  PhyslibColdAtoms.CondensateBell.counts N M V φ (α x) (β y) k l =
    ∑ r,
      ∑ s,
        PhyslibColdAtoms.CondensateBell.table N M V φ α β x y r s *
          (PhyslibColdAtoms.CondensateBell.draw N r k * PhyslibColdAtoms.CondensateBell.draw M s l)
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.channel`

Compose a local count response with the binomial draw.

```lean
def PhyslibColdAtoms.CondensateBell.channel {N : ℕ} (hN : 0 < N)
  (A : PhyslibQuantumMechanics.Fine.Response ℕ) : PhyslibQuantumMechanics.Fine.Response Bool
```

Definition:

```lean
def channel (hN : 0 < N) (A : Fine.Response ℕ) : Fine.Response Bool where
  mass x a r := ∑ k ∈ range (N + 1), draw N r k * A.mass x a k
  measurable _ _ := measurable_of_finite _
  nonneg x a r := sum_nonneg fun k _ => mul_nonneg (draw_nonneg ..) (A.nonneg x a k)
  total x r := by
    rw [sum_comm]
    simp only [← Finset.mul_sum, A.total, mul_one, draw_total hN]
```

### `PhyslibColdAtoms.CondensateBell.binned`

General stochastic binary readout of the two counts.

```lean
def PhyslibColdAtoms.CondensateBell.binned (N M : ℕ) (V φ : ℝ) (α β : Bool → ℝ)
  (A B : PhyslibQuantumMechanics.Fine.Response ℕ) : PhyslibQuantumMechanics.Fine.Table
```

Definition:

```lean
def binned (N M : ℕ) (V φ : ℝ) (α β : Bool → ℝ) (A B : Fine.Response ℕ) : Fine.Table :=
  fun x y a b => ∑ k ∈ range (N + 1), ∑ l ∈ range (M + 1),
    counts N M V φ (α x) (β y) k l * (A.mass x a k * B.mass y b l)
```

### `PhyslibColdAtoms.CondensateBell.binned_eq`

```lean
theorem PhyslibColdAtoms.CondensateBell.binned_eq {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (V φ : ℝ)
  (α β : Bool → ℝ) (A B : PhyslibQuantumMechanics.Fine.Response ℕ) (x y a b : Bool) :
  PhyslibColdAtoms.CondensateBell.binned N M V φ α β A B x y a b =
    ∑ r,
      ∑ s,
        PhyslibColdAtoms.CondensateBell.table N M V φ α β x y r s *
          ((PhyslibColdAtoms.CondensateBell.channel hN A).mass x a r *
            (PhyslibColdAtoms.CondensateBell.channel hM B).mass y b s)
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.binned_left`

```lean
theorem PhyslibColdAtoms.CondensateBell.binned_left {M : ℕ} (N : ℕ) (hM : 0 < M) (V φ : ℝ) (α β : Bool → ℝ)
  (A B : PhyslibQuantumMechanics.Fine.Response ℕ) (x y a : Bool) :
  ∑ b, PhyslibColdAtoms.CondensateBell.binned N M V φ α β A B x y a b =
    ∑ k ∈ Finset.range (N + 1), PhyslibColdAtoms.CondensateBell.weight N k * A.mass x a k
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.binned_right`

```lean
theorem PhyslibColdAtoms.CondensateBell.binned_right {N : ℕ} (hN : 0 < N) (M : ℕ) (V φ : ℝ) (α β : Bool → ℝ)
  (A B : PhyslibQuantumMechanics.Fine.Response ℕ) (x y b : Bool) :
  ∑ a, PhyslibColdAtoms.CondensateBell.binned N M V φ α β A B x y a b =
    ∑ l ∈ Finset.range (M + 1), PhyslibColdAtoms.CondensateBell.weight M l * B.mass y b l
```

Hypotheses:

- `hN : 0 < N`

### `PhyslibColdAtoms.CondensateBell.binned_valid`

```lean
theorem PhyslibColdAtoms.CondensateBell.binned_valid {M : ℕ} (N : ℕ) (hM : 0 < M) {V : ℝ} (hV : |V| ≤ 1)
  (φ : ℝ) (α β : Bool → ℝ) (A B : PhyslibQuantumMechanics.Fine.Response ℕ) :
  PhyslibQuantumMechanics.Fine.Valid (PhyslibColdAtoms.CondensateBell.binned N M V φ α β A B)
```

Hypotheses:

- `hM : 0 < M`
- `hV : |V| ≤ 1`

### `PhyslibColdAtoms.CondensateBell.binned_noSignalling`

```lean
theorem PhyslibColdAtoms.CondensateBell.binned_noSignalling {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (V φ : ℝ)
  (α β : Bool → ℝ) (A B : PhyslibQuantumMechanics.Fine.Response ℕ) :
  PhyslibQuantumMechanics.Fine.NoSignalling (PhyslibColdAtoms.CondensateBell.binned N M V φ α β A B)
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.mean`

Expected output sign at fixed input parity.

```lean
def PhyslibColdAtoms.CondensateBell.mean (D : PhyslibQuantumMechanics.Fine.Response Bool) (x r : Bool) :
  ℝ
```

Definition:

```lean
def mean (D : Fine.Response Bool) (x r : Bool) : ℝ := D.mass x false r - D.mass x true r
```

### `PhyslibColdAtoms.CondensateBell.offset`

Half the sum of the two conditional means.

```lean
def PhyslibColdAtoms.CondensateBell.offset (D : PhyslibQuantumMechanics.Fine.Response Bool) (x : Bool) :
  ℝ
```

Definition:

```lean
def offset (D : Fine.Response Bool) (x : Bool) : ℝ := (mean D x false + mean D x true) / 2
```

### `PhyslibColdAtoms.CondensateBell.gain`

Half the difference, measuring sensitivity to parity.

```lean
def PhyslibColdAtoms.CondensateBell.gain (D : PhyslibQuantumMechanics.Fine.Response Bool) (x : Bool) : ℝ
```

Definition:

```lean
def gain (D : Fine.Response Bool) (x : Bool) : ℝ := (mean D x false - mean D x true) / 2
```

### `PhyslibColdAtoms.CondensateBell.binned_corr`

```lean
theorem PhyslibColdAtoms.CondensateBell.binned_corr {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (V φ : ℝ)
  (α β : Bool → ℝ) (A B : PhyslibQuantumMechanics.Fine.Response ℕ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.corr (PhyslibColdAtoms.CondensateBell.binned N M V φ α β A B) x y =
    PhyslibColdAtoms.CondensateBell.offset (PhyslibColdAtoms.CondensateBell.channel hN A) x *
        PhyslibColdAtoms.CondensateBell.offset (PhyslibColdAtoms.CondensateBell.channel hM B) y +
      PhyslibColdAtoms.CondensateBell.gain (PhyslibColdAtoms.CondensateBell.channel hN A) x *
          PhyslibColdAtoms.CondensateBell.gain (PhyslibColdAtoms.CondensateBell.channel hM B) y *
        PhyslibQuantumMechanics.Fine.corr (PhyslibColdAtoms.CondensateBell.table N M V φ α β) x y
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.bin`

A fixed rule for turning the local setting and count into a bit.

```lean
def PhyslibColdAtoms.CondensateBell.bin (f : Bool → ℕ → Bool) : PhyslibQuantumMechanics.Fine.Response ℕ
```

Definition:

```lean
def bin (f : Bool → ℕ → Bool) : Fine.Response ℕ where
  mass x a k := if f x k = a then 1 else 0
  measurable _ _ := measurable_of_countable _
  nonneg _ _ _ := by split <;> norm_num
  total _ _ := by simp
```

### `PhyslibColdAtoms.CondensateBell.constantBin`

Assign +1 to every local result, including the empty port.

```lean
def PhyslibColdAtoms.CondensateBell.constantBin : PhyslibQuantumMechanics.Fine.Response ℕ
```

Definition:

```lean
def constantBin := bin fun _ _ => false
```

### `PhyslibColdAtoms.CondensateBell.parityBin`

Assign the product of all single-atom signs.

```lean
def PhyslibColdAtoms.CondensateBell.parityBin : PhyslibQuantumMechanics.Fine.Response ℕ
```

Definition:

```lean
def parityBin := bin fun _ => parity
```

### `PhyslibColdAtoms.CondensateBell.binned_parity`

```lean
theorem PhyslibColdAtoms.CondensateBell.binned_parity (N M : ℕ) (V φ : ℝ) (α β : Bool → ℝ) :
  PhyslibColdAtoms.CondensateBell.binned N M V φ α β PhyslibColdAtoms.CondensateBell.parityBin
      PhyslibColdAtoms.CondensateBell.parityBin =
    PhyslibColdAtoms.CondensateBell.table N M V φ α β
```

### `PhyslibColdAtoms.CondensateBell.constant_score`

```lean
theorem PhyslibColdAtoms.CondensateBell.constant_score {M : ℕ} (N : ℕ) (hM : 0 < M) (V φ : ℝ)
  (α β : Bool → ℝ) (x y : Bool) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibColdAtoms.CondensateBell.binned N M V φ α β
        PhyslibColdAtoms.CondensateBell.constantBin PhyslibColdAtoms.CondensateBell.constantBin)
      x y =
    2
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibColdAtoms.CondensateBell.parity_score`

```lean
theorem PhyslibColdAtoms.CondensateBell.parity_score {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (V φ : ℝ) :
  PhyslibQuantumMechanics.Fine.score
      (PhyslibColdAtoms.CondensateBell.binned N M V φ (PhyslibColdAtoms.CondensateBell.alice N)
        (PhyslibColdAtoms.CondensateBell.bob M φ) PhyslibColdAtoms.CondensateBell.parityBin
        PhyslibColdAtoms.CondensateBell.parityBin)
      false false =
    2 * √2 * V
```

Hypotheses:

- `hN : 0 < N`
- `hM : 0 < M`
