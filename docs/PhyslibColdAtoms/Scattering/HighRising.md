# The partial waves of large angular momentum rise up to the turning point

Module `PhyslibColdAtoms.Scattering.HighRising`, source [`PhyslibColdAtoms/Scattering/HighRising.lean`](../../../PhyslibColdAtoms/Scattering/HighRising.lean).

## Overview

`HighWaves` shows that a partial wave of large angular momentum has no turn before `kr = √(l(l+1))`. With the potential taken off the
centrifugal term, `Λ = l(l+1) - B`, it rises there at least as fast as `u'/u = √(Λ/r² - κ²)`. This makes the waves of a range of
wave numbers a family as in `HighSlopes`, with the length `√Λ/κ`.

## Key results

* `riseRate` : the lower bound of `u'/u`; `integral_riseRate` : its integral.
* `HighWave.rate_le` : **`u'/u ≥ √(Λ/r² - κ²)`**.
* `LongTail.rising` : the partial waves of a potential as such a family.
* `noPotential`, `noPotential_radial` : the free waves as the partial waves without a potential.

## A. The rate

### `PhyslibColdAtoms.Scattering.riseRate`

The lower bound of `u'/u`.

```lean
def PhyslibColdAtoms.Scattering.riseRate (Λ κ r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def riseRate (Λ κ r : ℝ) : ℝ := Real.sqrt (Λ / r ^ 2 - κ ^ 2)
```

### `PhyslibColdAtoms.Scattering.riseRate_sq_pos`

```lean
theorem PhyslibColdAtoms.Scattering.riseRate_sq_pos {Λ κ b r : ℝ} (hκ : 0 < κ) (hb : κ ^ 2 * b ^ 2 < Λ)
  (hr : 0 < r) (hrb : r ≤ b) : 0 < Λ / r ^ 2 - κ ^ 2
```

Hypotheses:

- `hκ : 0 < κ`
- `hb : κ ^ 2 * b ^ 2 < Λ`
- `hr : 0 < r`
- `hrb : r ≤ b`

### `PhyslibColdAtoms.Scattering.riseRate_pos`

```lean
theorem PhyslibColdAtoms.Scattering.riseRate_pos {Λ κ b r : ℝ} (hκ : 0 < κ) (hb : κ ^ 2 * b ^ 2 < Λ)
  (hr : 0 < r) (hrb : r ≤ b) : 0 < PhyslibColdAtoms.Scattering.riseRate Λ κ r
```

Hypotheses:

- `hκ : 0 < κ`
- `hb : κ ^ 2 * b ^ 2 < Λ`
- `hr : 0 < r`
- `hrb : r ≤ b`

### `PhyslibColdAtoms.Scattering.Λ_pos`

```lean
theorem PhyslibColdAtoms.Scattering.Λ_pos {Λ κ b : ℝ} (hb : κ ^ 2 * b ^ 2 < Λ) : 0 < Λ
```

Hypotheses:

- `hb : κ ^ 2 * b ^ 2 < Λ`

### `PhyslibColdAtoms.Scattering.riseRate_anti`

```lean
theorem PhyslibColdAtoms.Scattering.riseRate_anti {Λ κ b c : ℝ} (hb : κ ^ 2 * b ^ 2 < Λ) (hc : 0 ≤ c) :
  AntitoneOn (PhyslibColdAtoms.Scattering.riseRate Λ κ) (Set.Ioc c b)
```

Hypotheses:

- `hb : κ ^ 2 * b ^ 2 < Λ`
- `hc : 0 ≤ c`

### `PhyslibColdAtoms.Scattering.integral_riseRate`

**The length of the rise**: `∫ κ/g ≤ √Λ/κ`.

```lean
theorem PhyslibColdAtoms.Scattering.integral_riseRate {Λ κ b c : ℝ} (hκ : 0 < κ) (hb : κ ^ 2 * b ^ 2 < Λ)
  (hc : 0 ≤ c) :
  MeasureTheory.IntegrableOn (fun r => κ / PhyslibColdAtoms.Scattering.riseRate Λ κ r) (Set.Ioc c b)
      MeasureTheory.volume ∧
    ∫ (r : ℝ) in Set.Ioc c b, κ / PhyslibColdAtoms.Scattering.riseRate Λ κ r ≤ √Λ / κ
```

Hypotheses:

- `hκ : 0 < κ`
- `hb : κ ^ 2 * b ^ 2 < Λ`
- `hc : 0 ≤ c`

## B. High waves rise at this rate

### `PhyslibColdAtoms.Scattering.HighWave.rate_le`

**`u'/u ≥ √(Λ/r² - κ²)`** up to the turning point.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.rate_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {Λ κ b : ℝ} (hkκ : k ≤ κ)
  (hb : κ ^ 2 * b ^ 2 < Λ) (hbt : b ≤ σ ^ 2 / k) (hΛ : Λ + B₀ ≤ ↑l * (↑l + 1))
  (h0 : Filter.Tendsto (fun r => u r / r) (nhdsWithin c (Set.Ioi c)) (nhds 0)) {r : ℝ}
  (hr : r ∈ Set.Ioc c b) : PhyslibColdAtoms.Scattering.riseRate Λ κ r * u r ≤ p r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hkκ : k ≤ κ`
- `hb : κ ^ 2 * b ^ 2 < Λ`
- `hbt : b ≤ σ ^ 2 / k`
- `hΛ : Λ + B₀ ≤ ↑l * (↑l + 1)`
- `h0 : Filter.Tendsto (fun r => u r / r) (nhdsWithin c (Set.Ioi c)) (nhds 0)`
- `hr : r ∈ Set.Ioc c b`

### `PhyslibColdAtoms.Scattering.HighWave.ratio_le_pow`

The wave grows at least as `r¹⁰` up to half of `b`.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.ratio_le_pow {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {b : ℝ} (hbt : b ≤ σ ^ 2 / k)
  {s : ℝ} (hs : s ∈ Set.Ioc c b) : u s / u b ≤ (2 * s / b) ^ 10
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hbt : b ≤ σ ^ 2 / k`
- `hs : s ∈ Set.Ioc c b`

### `PhyslibColdAtoms.Scattering.HighWave.logSlope_le`

A bound of `u'/u` at the distance `a`, from the size of the equation just below it.

```lean
theorem PhyslibColdAtoms.Scattering.HighWave.logSlope_le {U : ℝ → ℝ} {l : ℕ} {k c D B₀ σ : ℝ} {u p : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p) {a «δ» Q : ℝ} (hδ : 0 < «δ»)
  (ha : c < a - «δ») (ha2 : a ≤ σ ^ 2 / (2 * k)) (hQ0 : 0 ≤ Q)
  (hQ : ∀ (s : ℝ), a - «δ» < s → s ≤ a → ↑l * (↑l + 1) / s ^ 2 + (U s - k ^ 2) ≤ Q) :
  p a / u a ∈ Set.Icc 0 (1 / «δ» + «δ» * Q)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.HighWave U l k c D B₀ σ u p`
- `hδ : 0 < «δ»`
- `ha : c < a - «δ»`
- `ha2 : a ≤ σ ^ 2 / (2 * k)`
- `hQ0 : 0 ≤ Q`
- `hQ : ∀ (s : ℝ), a - «δ» < s → s ≤ a → ↑l * (↑l + 1) / s ^ 2 + (U s - k ^ 2) ≤ Q`

## C. The partial waves as a family

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_radial_div`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_radial_div (L : PhyslibColdAtoms.Scattering.LongTail)
  {l : ℕ} (hl : 1 ≤ l) (k : ℝ) :
  Filter.Tendsto (fun r => L.radial l k r / r) (nhdsWithin L.core (Set.Ioi L.core)) (nhds 0)
```

Hypotheses:

- `hl : 1 ≤ l`

### `PhyslibColdAtoms.Scattering.LongTail.rising`

**The partial waves of a range of wave numbers rise** up to the turning point.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.rising (L : PhyslibColdAtoms.Scattering.LongTail) {l : ℕ}
  (hl : 1 ≤ l) {D B₀ σ Λ κ b k₁ : ℝ} (hk₁ : 0 ≤ k₁) (hκ : 0 < κ)
  (hw :
    ∀ k ∈ Set.Ioo k₁ κ,
      PhyslibColdAtoms.Scattering.HighWave L.U l k L.core D B₀ σ (L.radial l k) (L.radialSlope l k))
  (hb : κ ^ 2 * b ^ 2 < Λ) (hbt : b ≤ σ ^ 2 / κ) (hΛ : Λ + B₀ ≤ ↑l * (↑l + 1)) :
  PhyslibColdAtoms.Scattering.Rising L.U l L.core b κ (√Λ / κ)
    (PhyslibColdAtoms.Scattering.riseRate Λ κ) (Set.Ioo k₁ κ) (fun k => L.radial l k) fun k =>
    L.radialSlope l k
```

Hypotheses:

- `hl : 1 ≤ l`
- `hk₁ : 0 ≤ k₁`
- `hκ : 0 < κ`
- `hw : ∀ k ∈ Set.Ioo k₁ κ, PhyslibColdAtoms.Scattering.HighWave L.U l k L.core D B₀ σ (L.radial l k) (L.radialSlope l k)`
- `hb : κ ^ 2 * b ^ 2 < Λ`
- `hbt : b ≤ σ ^ 2 / κ`
- `hΛ : Λ + B₀ ≤ ↑l * (↑l + 1)`

## D. No potential

### `PhyslibColdAtoms.Scattering.noPotential`

The case without a potential and without a core.

```lean
def PhyslibColdAtoms.Scattering.noPotential : PhyslibColdAtoms.Scattering.LongTail
```

Definition:

```lean
noncomputable def noPotential : LongTail where
  U := fun _ => 0
  core := 0
  bound := 0
  core_nonneg := le_rfl
  boundedBy := ⟨measurable_const, fun _ => by simp⟩
  integrable := by simp
```

### `PhyslibColdAtoms.Scattering.noPotential_radial`

**Without a potential the partial waves are the free waves.**

```lean
theorem PhyslibColdAtoms.Scattering.noPotential_radial {l : ℕ} (hl : 1 ≤ l) {k : ℝ} (hk : 0 < k) :
  ∃ A,
    ∀ (r : ℝ),
      0 < r →
        PhyslibColdAtoms.Scattering.noPotential.radial l k r =
            A * PhyslibColdAtoms.Scattering.freeS l (k * r) ∧
          PhyslibColdAtoms.Scattering.noPotential.radialSlope l k r =
            A * (k * PhyslibColdAtoms.Scattering.freeS' l (k * r))
```

Hypotheses:

- `hl : 1 ≤ l`
- `hk : 0 < k`
