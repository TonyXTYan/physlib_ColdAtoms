# Waves below the turning point as functions of the energy

Module `PhyslibColdAtoms.Scattering.HighSlopes`, source [`PhyslibColdAtoms/Scattering/HighSlopes.lean`](../../../PhyslibColdAtoms/Scattering/HighSlopes.lean).

## Overview

Up to the turning point a wave `u` of large angular momentum rises, `u'/u ≥ g`. How `u'/u` depends on the wave number `k` is then
simple: `∂(u'/u)/∂k = -2k ∫ u²/u(r)²`, and the integral is at most `1/(2g)`. The ratio of the wave at two distances follows, and
its slopes too. All of them are bounded by powers of one length, `S = ∫ k/g`, which is about the turning point itself.

## Key results

* `Rising` : a family of rising waves.
* `Rising.hasDerivAt_logSlope` : **the slope of `u'/u` in the wave number**.
* `Rising.hasDerivAt_ratio`, `Rising.hasDerivAt_share`, `Rising.hasDerivAt_drift` : the ratio of two values, and its slopes.

### `PhyslibColdAtoms.Scattering.Rising`

**A family of rising waves** between the core `c` and a distance `b`, one for each wave number in `J`. `g` bounds `u'/u` from
below, and `S` bounds `∫ κ/g`.

```lean
structure PhyslibColdAtoms.Scattering.Rising (U : ℝ → ℝ) (l : ℕ) (c b κ S : ℝ) (g : ℝ → ℝ) (J : Set ℝ)
  (u p : ℝ → ℝ → ℝ) : Prop
```

Definition:

```lean
structure Rising (U : ℝ → ℝ) (l : ℕ) (c b κ S : ℝ) (g : ℝ → ℝ) (J : Set ℝ) (u p : ℝ → ℝ → ℝ) : Prop where
  c_nonneg : 0 ≤ c
  isOpen : IsOpen J
  range : ∀ k ∈ J, 0 < k ∧ k ≤ κ
  tail : ∀ k ∈ J, ∀ ρ, c < ρ → TailWave U l k ρ (u k) (p k)
  g_pos : ∀ r ∈ Ioc c b, 0 < g r
  g_anti : AntitoneOn g (Ioc c b)
  g_int : IntegrableOn (fun r => κ / g r) (Ioc c b)
  g_le : ∫ r in Ioc c b, κ / g r ≤ S
  pos : ∀ k ∈ J, ∀ r ∈ Ioc c b, 0 < u k r
  rises : ∀ k ∈ J, ∀ r ∈ Ioc c b, g r * u k r ≤ p k r
  wronskian : ∀ k ∈ J, ∀ k' ∈ J, Tendsto (fun r => p k r * u k' r - u k r * p k' r) (𝓝[>] c) (𝓝 0)
  smooth : ∀ k ∈ J, ∀ r ∈ Ioc c b, ContDiffAt ℝ 2 (fun k => u k r) k ∧ ContDiffAt ℝ 2 (fun k => p k r) k
```

## A. The wave as a function of the distance

### `PhyslibColdAtoms.Scattering.Rising.hasDerivAt`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.hasDerivAt {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k r : ℝ} (hk : k ∈ J) (hr : c < r) : HasDerivAt (u k) (p k r) r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hr : c < r`

### `PhyslibColdAtoms.Scattering.Rising.continuousOn_u`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.continuousOn_u {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p) {k : ℝ}
  (hk : k ∈ J) : ContinuousOn (u k) (Set.Ioi c)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`

### `PhyslibColdAtoms.Scattering.Rising.continuousOn_p`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.continuousOn_p {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p) {k : ℝ}
  (hk : k ∈ J) : ContinuousOn (p k) (Set.Ioi c)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`

### `PhyslibColdAtoms.Scattering.Rising.p_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.p_nonneg {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k r : ℝ} (hk : k ∈ J) (hr : r ∈ Set.Ioc c b) : 0 ≤ p k r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hr : r ∈ Set.Ioc c b`

### `PhyslibColdAtoms.Scattering.Rising.mono`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.mono {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ} {J : Set ℝ}
  {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p) {k s r : ℝ}
  (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) : u k s ≤ u k r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hs : c < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.logSlope`

`u'/u`.

```lean
def PhyslibColdAtoms.Scattering.logSlope (u p : ℝ → ℝ → ℝ) (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def _root_.PhyslibColdAtoms.Scattering.logSlope (u p : ℝ → ℝ → ℝ) (k r : ℝ) : ℝ := p k r / u k r
```

### `PhyslibColdAtoms.Scattering.ratio`

The ratio `u(s)/u(r)`.

```lean
def PhyslibColdAtoms.Scattering.ratio (u : ℝ → ℝ → ℝ) (k s r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def _root_.PhyslibColdAtoms.Scattering.ratio (u : ℝ → ℝ → ℝ) (k s r : ℝ) : ℝ := u k s / u k r
```

### `PhyslibColdAtoms.Scattering.share`

`∫ u²/u(r)²`, from the core to `r`.

```lean
def PhyslibColdAtoms.Scattering.share (u : ℝ → ℝ → ℝ) (c k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def _root_.PhyslibColdAtoms.Scattering.share (u : ℝ → ℝ → ℝ) (c k r : ℝ) : ℝ := ∫ s in c..r, ratio u k s r ^ 2
```

### `PhyslibColdAtoms.Scattering.Rising.ratio_mem`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.ratio_mem {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k s r : ℝ} (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) :
  PhyslibColdAtoms.Scattering.ratio u k s r ∈ Set.Ioc 0 1
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hs : c < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.Rising.continuousOn_ratio`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.continuousOn_ratio {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p) {k : ℝ}
  (hk : k ∈ J) (r : ℝ) :
  ContinuousOn (fun s => PhyslibColdAtoms.Scattering.ratio u k s r) (Set.Ioi c)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`

### `PhyslibColdAtoms.Scattering.Rising.integrableOn_ratio_mul`

Products of ratios can be integrated from the core on.

```lean
theorem PhyslibColdAtoms.Scattering.Rising.integrableOn_ratio_mul {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ}
  {g : ℝ → ℝ} {J : Set ℝ} {u p : ℝ → ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p) {k k' r : ℝ} (hk : k ∈ J)
  (hk' : k' ∈ J) (hr : r ∈ Set.Ioc c b) :
  MeasureTheory.IntegrableOn
    (fun s =>
      PhyslibColdAtoms.Scattering.ratio u k s r * PhyslibColdAtoms.Scattering.ratio u k' s r)
    (Set.Ioc c r) MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hk' : k' ∈ J`
- `hr : r ∈ Set.Ioc c b`

### `PhyslibColdAtoms.Scattering.Rising.logSlope_sub`

**The Wronskian** of the waves of two wave numbers, divided by both waves.

```lean
theorem PhyslibColdAtoms.Scattering.Rising.logSlope_sub {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k k' r : ℝ} (hk : k ∈ J) (hk' : k' ∈ J) (hr : r ∈ Set.Ioc c b) :
  PhyslibColdAtoms.Scattering.logSlope u p k r - PhyslibColdAtoms.Scattering.logSlope u p k' r =
    (k' ^ 2 - k ^ 2) *
      ∫ (s : ℝ) in c..r,
        PhyslibColdAtoms.Scattering.ratio u k s r * PhyslibColdAtoms.Scattering.ratio u k' s r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hk' : k' ∈ J`
- `hr : r ∈ Set.Ioc c b`

### `PhyslibColdAtoms.Scattering.Rising.share_mem`

**The share is small**: `∫ u²/u(r)² ≤ 1/(2g(r))`.

```lean
theorem PhyslibColdAtoms.Scattering.Rising.share_mem {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k r : ℝ} (hk : k ∈ J) (hr : r ∈ Set.Ioc c b) :
  PhyslibColdAtoms.Scattering.share u c k r ∈ Set.Icc 0 (1 / (2 * g r))
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hr : r ∈ Set.Ioc c b`

## B. The slopes in the wave number

### `PhyslibColdAtoms.Scattering.Rising.continuousAt_ratio`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.continuousAt_ratio {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k s r : ℝ} (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) :
  ContinuousAt (fun k => PhyslibColdAtoms.Scattering.ratio u k s r) k
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hs : c < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.Rising.hasDerivAt_logSlope`

**The slope of `u'/u` in the wave number.**

```lean
theorem PhyslibColdAtoms.Scattering.Rising.hasDerivAt_logSlope {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k r : ℝ} (hk : k ∈ J) (hr : r ∈ Set.Ioc c b) :
  HasDerivAt (fun k => PhyslibColdAtoms.Scattering.logSlope u p k r)
    (-(2 * k * PhyslibColdAtoms.Scattering.share u c k r)) k
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hr : r ∈ Set.Ioc c b`

### `PhyslibColdAtoms.Scattering.drift`

The slope of `log(u(s)/u(r))`.

```lean
def PhyslibColdAtoms.Scattering.drift (u : ℝ → ℝ → ℝ) (c k s r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def _root_.PhyslibColdAtoms.Scattering.drift (u : ℝ → ℝ → ℝ) (c k s r : ℝ) : ℝ := ∫ t in s..r, 2 * k * share u c k t
```

### `PhyslibColdAtoms.Scattering.shareSlope`

The slope of the share.

```lean
def PhyslibColdAtoms.Scattering.shareSlope (u : ℝ → ℝ → ℝ) (c k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def _root_.PhyslibColdAtoms.Scattering.shareSlope (u : ℝ → ℝ → ℝ) (c k r : ℝ) : ℝ :=
  ∫ s in c..r, 2 * ratio u k s r ^ 2 * drift u c k s r
```

### `PhyslibColdAtoms.Scattering.driftSlope`

The slope of the drift.

```lean
def PhyslibColdAtoms.Scattering.driftSlope (u : ℝ → ℝ → ℝ) (c k s r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def _root_.PhyslibColdAtoms.Scattering.driftSlope (u : ℝ → ℝ → ℝ) (c k s r : ℝ) : ℝ :=
  ∫ t in s..r, (2 * share u c k t + 2 * k * shareSlope u c k t)
```

### `PhyslibColdAtoms.Scattering.Rising.continuousOn_logSlope`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.continuousOn_logSlope {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ}
  {g : ℝ → ℝ} {J : Set ℝ} {u p : ℝ → ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p) {k : ℝ} (hk : k ∈ J) :
  ContinuousOn (PhyslibColdAtoms.Scattering.logSlope u p k) (Set.Ioc c b)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`

### `PhyslibColdAtoms.Scattering.Rising.continuousOn_share`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.continuousOn_share {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p) {k : ℝ}
  (hk : k ∈ J) : ContinuousOn (PhyslibColdAtoms.Scattering.share u c k) (Set.Ioc c b)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`

### `PhyslibColdAtoms.Scattering.Rising.rate_mem`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.rate_mem {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k r : ℝ} (hk : k ∈ J) (hr : r ∈ Set.Ioc c b) :
  2 * k * PhyslibColdAtoms.Scattering.share u c k r ∈ Set.Icc 0 (κ / g r)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hr : r ∈ Set.Ioc c b`

### `PhyslibColdAtoms.Scattering.Rising.integrable_rate`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.integrable_rate {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {s r : ℝ} (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) :
  IntervalIntegrable (fun t => κ / g t) MeasureTheory.volume s r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hs : c < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.Rising.integral_rate_le`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.integral_rate_le {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k s r : ℝ} (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) : ∫ (t : ℝ) in s..r, κ / g t ≤ S
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hs : c < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.Rising.uIcc_sub`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.uIcc_sub {c b s r : ℝ} (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) :
  Set.uIcc s r ⊆ Set.Ioc c b
```

Hypotheses:

- `hs : c < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.Rising.S_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.S_nonneg {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k r : ℝ} (hk : k ∈ J) (hr : r ∈ Set.Ioc c b) : 0 ≤ S
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hr : r ∈ Set.Ioc c b`

### `PhyslibColdAtoms.Scattering.Rising.drift_mem`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.drift_mem {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k s r : ℝ} (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) :
  PhyslibColdAtoms.Scattering.drift u c k s r ∈ Set.Icc 0 S
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hs : c < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.Rising.ratio_eq_exp`

The ratio of two values from `u'/u` in between.

```lean
theorem PhyslibColdAtoms.Scattering.Rising.ratio_eq_exp {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k s r : ℝ} (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) :
  PhyslibColdAtoms.Scattering.ratio u k s r =
    Real.exp (-∫ (t : ℝ) in s..r, PhyslibColdAtoms.Scattering.logSlope u p k t)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hs : c < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.Rising.hasDerivAt_ratio`

**The slope of the ratio of two values.**

```lean
theorem PhyslibColdAtoms.Scattering.Rising.hasDerivAt_ratio {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k s r : ℝ} (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) :
  HasDerivAt (fun k => PhyslibColdAtoms.Scattering.ratio u k s r)
    (PhyslibColdAtoms.Scattering.ratio u k s r * PhyslibColdAtoms.Scattering.drift u c k s r) k
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hs : c < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.Rising.continuousOn_drift`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.continuousOn_drift {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k r : ℝ} (hk : k ∈ J) (hr : r ∈ Set.Ioc c b) :
  ContinuousOn (fun s => PhyslibColdAtoms.Scattering.drift u c k s r) (Set.Ioc c r)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hr : r ∈ Set.Ioc c b`

### `PhyslibColdAtoms.Scattering.Rising.hasDerivAt_share`

**The slope of the share.**

```lean
theorem PhyslibColdAtoms.Scattering.Rising.hasDerivAt_share {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k r : ℝ} (hk : k ∈ J) (hr : r ∈ Set.Ioc c b) :
  HasDerivAt (fun k => PhyslibColdAtoms.Scattering.share u c k r)
    (PhyslibColdAtoms.Scattering.shareSlope u c k r) k
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hr : r ∈ Set.Ioc c b`

### `PhyslibColdAtoms.Scattering.Rising.shareSlope_mem`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.shareSlope_mem {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k r : ℝ} (hk : k ∈ J) (hr : r ∈ Set.Ioc c b) :
  PhyslibColdAtoms.Scattering.shareSlope u c k r ∈
    Set.Icc 0 (2 * S * PhyslibColdAtoms.Scattering.share u c k r)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hr : r ∈ Set.Ioc c b`

### `PhyslibColdAtoms.Scattering.Rising.aestronglyMeasurable_shareSlope`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.aestronglyMeasurable_shareSlope {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ}
  {g : ℝ → ℝ} {J : Set ℝ} {u p : ℝ → ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p) {k : ℝ} (hk : k ∈ J) :
  MeasureTheory.AEStronglyMeasurable (PhyslibColdAtoms.Scattering.shareSlope u c k)
    (MeasureTheory.volume.restrict (Set.Ioc c b))
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`

### `PhyslibColdAtoms.Scattering.Rising.hasDerivAt_drift`

**The slope of the drift.**

```lean
theorem PhyslibColdAtoms.Scattering.Rising.hasDerivAt_drift {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k s r : ℝ} (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) :
  HasDerivAt (fun k => PhyslibColdAtoms.Scattering.drift u c k s r)
    (PhyslibColdAtoms.Scattering.driftSlope u c k s r) k
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hk : k ∈ J`
- `hs : c < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`

### `PhyslibColdAtoms.Scattering.Rising.driftSlope_mem`

```lean
theorem PhyslibColdAtoms.Scattering.Rising.driftSlope_mem {U : ℝ → ℝ} {l : ℕ} {c b κ S : ℝ} {g : ℝ → ℝ}
  {J : Set ℝ} {u p : ℝ → ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p)
  {k s r : ℝ} (hκ : 1 ≤ κ * S) (hk : k ∈ J) (hs : c < s) (hsr : s ≤ r) (hr : r ≤ b) :
  PhyslibColdAtoms.Scattering.driftSlope u c k s r ∈ Set.Icc 0 (3 * S ^ 2)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Rising U l c b κ S g J u p`
- `hκ : 1 ≤ κ * S`
- `hk : k ∈ J`
- `hs : c < s`
- `hsr : s ≤ r`
- `hr : r ≤ b`
