# What the potential does to a wave below the turning point

Module `PhyslibColdAtoms.Scattering.HighGap`, source [`PhyslibColdAtoms/Scattering/HighGap.lean`](../../../PhyslibColdAtoms/Scattering/HighGap.lean).

## Overview

For large angular momentum the wave `u` with the potential and the free wave `v` both rise up to the turning point `b`. The
difference of `u'/u` and `v'/v` there is `∫ U(s) u(s)v(s)/(u(b)v(b)) ds`, up to what comes from the core, and that is tiny. With the
slopes of `HighSlopes` this difference and its two slopes in the wave number are small too.

## Key results

* `gap_eq` : the difference as an integral over the potential.
* `gap_slopes` : **the bounds of the difference and its two slopes**.

### `PhyslibColdAtoms.Scattering.pairRatio`

The product of the two ratios.

```lean
def PhyslibColdAtoms.Scattering.pairRatio (u v : ℝ → ℝ → ℝ) (k s r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairRatio (u v : ℝ → ℝ → ℝ) (k s r : ℝ) : ℝ := ratio u k s r * ratio v k s r
```

### `PhyslibColdAtoms.Scattering.gap`

The difference of `u'/u` and `v'/v`.

```lean
def PhyslibColdAtoms.Scattering.gap (u p v q : ℝ → ℝ → ℝ) (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def gap (u p v q : ℝ → ℝ → ℝ) (k r : ℝ) : ℝ := logSlope u p k r - logSlope v q k r
```

### `PhyslibColdAtoms.Scattering.pairRatio_mem`

```lean
theorem PhyslibColdAtoms.Scattering.pairRatio_mem {U : ℝ → ℝ} {l : ℕ} {c c' b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p v q : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  (h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q) {k s r : ℝ} (hk : k ∈ J)
  (hs : c < s) (hs' : c' < s) (hsr : s ≤ r) (hr : r ≤ b) :
  PhyslibColdAtoms.Scattering.pairRatio u v k s r ∈ Set.Ioc 0 1
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q`
- `hk : k ∈ J`
- `hs : c < s`
- `hs' : c' < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.continuousOn_pairRatio`

```lean
theorem PhyslibColdAtoms.Scattering.continuousOn_pairRatio {U : ℝ → ℝ} {l : ℕ} {c c' b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p v q : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  (h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q) {k a : ℝ} (hk : k ∈ J)
  (ha : c < a) (ha' : c' < a) (r : ℝ) :
  ContinuousOn (fun s => PhyslibColdAtoms.Scattering.pairRatio u v k s r) (Set.Ici a)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q`
- `hk : k ∈ J`
- `ha : c < a`
- `ha' : c' < a`

### `PhyslibColdAtoms.Scattering.gap_eq`

**The difference as an integral over the potential.**

```lean
theorem PhyslibColdAtoms.Scattering.gap_eq {U : ℝ → ℝ} {l : ℕ} {c c' b κ S : ℝ} {g : ℝ → ℝ} {J : Set ℝ}
  {u p v q : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  (h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q) {k r a : ℝ} (hk : k ∈ J)
  (ha : c < a) (ha' : c' < a) (har : a ≤ r) (hr : r ≤ b) :
  PhyslibColdAtoms.Scattering.gap u p v q k r =
    PhyslibColdAtoms.Scattering.gap u p v q k a * PhyslibColdAtoms.Scattering.pairRatio u v k a r +
      ∫ (s : ℝ) in a..r, U s * PhyslibColdAtoms.Scattering.pairRatio u v k s r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q`
- `hk : k ∈ J`
- `ha : c < a`
- `ha' : c' < a`
- `har : a ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.contDiffAt_gap`

```lean
theorem PhyslibColdAtoms.Scattering.contDiffAt_gap {U : ℝ → ℝ} {l : ℕ} {c c' b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p v q : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  (h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q) {k r : ℝ} (hk : k ∈ J)
  (hr : r ∈ Set.Ioc c b) (hr' : r ∈ Set.Ioc c' b) :
  ContDiffAt ℝ 2 (fun k => PhyslibColdAtoms.Scattering.gap u p v q k r) k
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q`
- `hk : k ∈ J`
- `hr : r ∈ Set.Ioc c b`
- `hr' : r ∈ Set.Ioc c' b`

### `PhyslibColdAtoms.Scattering.contDiffAt_pairRatio`

```lean
theorem PhyslibColdAtoms.Scattering.contDiffAt_pairRatio {U : ℝ → ℝ} {l : ℕ} {c c' b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p v q : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  (h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q) {k s r : ℝ} (hk : k ∈ J)
  (hs : c < s) (hs' : c' < s) (hsr : s ≤ r) (hr : r ≤ b) :
  ContDiffAt ℝ 2 (fun k => PhyslibColdAtoms.Scattering.pairRatio u v k s r) k
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q`
- `hk : k ∈ J`
- `hs : c < s`
- `hs' : c' < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.pairDrift`

The sum of the two drifts.

```lean
def PhyslibColdAtoms.Scattering.pairDrift (u v : ℝ → ℝ → ℝ) (c c' k s r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairDrift (u v : ℝ → ℝ → ℝ) (c c' k s r : ℝ) : ℝ := drift u c k s r + drift v c' k s r
```

### `PhyslibColdAtoms.Scattering.pairDriftSlope`

Its slope.

```lean
def PhyslibColdAtoms.Scattering.pairDriftSlope (u v : ℝ → ℝ → ℝ) (c c' k s r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairDriftSlope (u v : ℝ → ℝ → ℝ) (c c' k s r : ℝ) : ℝ := driftSlope u c k s r + driftSlope v c' k s r
```

### `PhyslibColdAtoms.Scattering.hasDerivAt_pairRatio`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_pairRatio {U : ℝ → ℝ} {l : ℕ} {c c' b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p v q : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  (h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q) {k s r : ℝ} (hk : k ∈ J)
  (hs : c < s) (hs' : c' < s) (hsr : s ≤ r) (hr : r ≤ b) :
  HasDerivAt (fun k => PhyslibColdAtoms.Scattering.pairRatio u v k s r)
      (PhyslibColdAtoms.Scattering.pairRatio u v k s r *
        PhyslibColdAtoms.Scattering.pairDrift u v c c' k s r)
      k ∧
    HasDerivAt
      (fun k =>
        PhyslibColdAtoms.Scattering.pairRatio u v k s r *
          PhyslibColdAtoms.Scattering.pairDrift u v c c' k s r)
      (PhyslibColdAtoms.Scattering.pairRatio u v k s r *
        (PhyslibColdAtoms.Scattering.pairDrift u v c c' k s r ^ 2 +
          PhyslibColdAtoms.Scattering.pairDriftSlope u v c c' k s r))
      k
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q`
- `hk : k ∈ J`
- `hs : c < s`
- `hs' : c' < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.pairDrift_mem`

```lean
theorem PhyslibColdAtoms.Scattering.pairDrift_mem {U : ℝ → ℝ} {l : ℕ} {c c' b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p v q : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  (h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q) {k s r : ℝ}
  (hκ : 1 ≤ κ * S) (hk : k ∈ J) (hs : c < s) (hs' : c' < s) (hsr : s ≤ r) (hr : r ≤ b) :
  PhyslibColdAtoms.Scattering.pairDrift u v c c' k s r ∈ Set.Icc 0 (2 * S) ∧
    PhyslibColdAtoms.Scattering.pairDrift u v c c' k s r ^ 2 +
        PhyslibColdAtoms.Scattering.pairDriftSlope u v c c' k s r ∈
      Set.Icc 0 (10 * S ^ 2)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q`
- `hκ : 1 ≤ κ * S`
- `hk : k ∈ J`
- `hs : c < s`
- `hs' : c' < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.pairRatio_slopes`

**The ratio and its slopes.**

```lean
theorem PhyslibColdAtoms.Scattering.pairRatio_slopes {U : ℝ → ℝ} {l : ℕ} {c c' b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p v q : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  (h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q) {k₀ s r : ℝ}
  (hκ : 1 ≤ κ * S) (hk : k₀ ∈ J) (hs : c < s) (hs' : c' < s) (hsr : s ≤ r) (hr : r ≤ b) :
  PhyslibColdAtoms.Scattering.SlopesLe (fun k => PhyslibColdAtoms.Scattering.pairRatio u v k s r) k₀
    (10 * PhyslibColdAtoms.Scattering.pairRatio u v k₀ s r) S
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q`
- `hκ : 1 ≤ κ * S`
- `hk : k₀ ∈ J`
- `hs : c < s`
- `hs' : c' < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.gap_near_slopes`

The difference near the core.

```lean
theorem PhyslibColdAtoms.Scattering.gap_near_slopes {U : ℝ → ℝ} {l : ℕ} {c c' b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p v q : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  (h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q) {k₀ a : ℝ}
  (hκ : 1 ≤ κ * S) (hS1 : 1 ≤ S) (hk : k₀ ∈ J) (ha : a ∈ Set.Ioc c b) (ha' : a ∈ Set.Ioc c' b)
  {Y : ℝ} (hY : |PhyslibColdAtoms.Scattering.gap u p v q k₀ a| ≤ Y) :
  PhyslibColdAtoms.Scattering.SlopesLe (fun k => PhyslibColdAtoms.Scattering.gap u p v q k a) k₀
    (Y + 3 * κ / g a) S
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q`
- `hκ : 1 ≤ κ * S`
- `hS1 : 1 ≤ S`
- `hk : k₀ ∈ J`
- `ha : a ∈ Set.Ioc c b`
- `ha' : a ∈ Set.Ioc c' b`
- `hY : |PhyslibColdAtoms.Scattering.gap u p v q k₀ a| ≤ Y`

### `PhyslibColdAtoms.Scattering.gap_slopes`

**The difference at the distance `b` and its two slopes in the wave number.** `W` bounds the potential times the ratio of the
waves, and `Y` the difference near the core.

```lean
theorem PhyslibColdAtoms.Scattering.gap_slopes {U : ℝ → ℝ} {l : ℕ} {c c' b κ S D : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p v q : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  (h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q) {k₀ a : ℝ}
  (hU : Measurable U) (hD : ∀ (s : ℝ), a < s → |U s| ≤ D) (hκ : 1 ≤ κ * S) (hS1 : 1 ≤ S)
  (hk : k₀ ∈ J) (ha : c < a) (ha' : c' < a) (hab : a ≤ b) {Y A : ℝ}
  (hY : |PhyslibColdAtoms.Scattering.gap u p v q k₀ a| ≤ Y) {W : ℝ → ℝ}
  (hW : IntervalIntegrable W MeasureTheory.volume a b)
  (hUW : ∀ s ∈ Set.Ioc a b, |U s| * PhyslibColdAtoms.Scattering.pairRatio u v k₀ s b ≤ W s)
  (hA : ∫ (s : ℝ) in a..b, W s ≤ A) :
  PhyslibColdAtoms.Scattering.SlopesLe (fun k => PhyslibColdAtoms.Scattering.gap u p v q k b) k₀
    (4 * ((Y + 3 * κ / g a) * (10 * PhyslibColdAtoms.Scattering.pairRatio u v k₀ a b)) + 10 * A) S
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `h' : PhyslibColdAtoms.Scattering.Rising (fun x => 0) l c' b κ S g J v q`
- `hU : Measurable U`
- `hD : ∀ (s : ℝ), a < s → |U s| ≤ D`
- `hκ : 1 ≤ κ * S`
- `hS1 : 1 ≤ S`
- `hk : k₀ ∈ J`
- `ha : c < a`
- `ha' : c' < a`
- `hab : a ≤ b`
- `hY : |PhyslibColdAtoms.Scattering.gap u p v q k₀ a| ≤ Y`
- `hW : IntervalIntegrable W MeasureTheory.volume a b`
- `hUW : ∀ s ∈ Set.Ioc a b, |U s| * PhyslibColdAtoms.Scattering.pairRatio u v k₀ s b ≤ W s`
- `hA : ∫ (s : ℝ) in a..b, W s ≤ A`
