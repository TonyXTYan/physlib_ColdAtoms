# How the amplitude of a partial wave changes along a tail

Module `PhyslibColdAtoms.Scattering.AmplitudeFlow`, source [`PhyslibColdAtoms/Scattering/AmplitudeFlow.lean`](../../../PhyslibColdAtoms/Scattering/AmplitudeFlow.lean).

## Overview

At each distance `r` the wave of angular momentum `l` can be written with the free waves as
`u = A ŝ_l(kr) + B ĉ_l(kr)`, with `A` and `B` that would be constant without a potential. The
amplitude `f(r) = (B/k)/(A - iB)` is the one of the potential cut off at `r`. Along a tail it changes
as

`f'(r) = -U(r) u(r)² / (k² (A - iB)²)`,

so a tail changes it by at most `∫ |U| u²/(k²(A² + B²)) dr`. `FreeEnvelope` bounds `u²/(A² + B²)`.

## Key results

* `TailWave.norm_flow_sub_le` : the bound above, for a measurable tail.
* `TailWave.grows_near`, `TailWave.grows_far` : a wave that grows at `R` keeps growing up to
  `kr = 1`, and does not turn round before the turning point, if `r²|U| ≤ 1/4` in the tail.
* `TailWave.norm_flow_le` : **for `|U| ≤ D/r⁶`** the amplitude beyond `a` changes by at most
  `D k² (c₁/a + c₂ k)`, with constants `c₁`, `c₂` that fall fast enough with `l` to be summed.

### `PhyslibColdAtoms.Scattering.TailWave`

A wave `u'' = (l(l+1)/r² + U - k²) u` on `[R, ∞)`.

```lean
structure PhyslibColdAtoms.Scattering.TailWave (U : ℝ → ℝ) (l : ℕ) (k R : ℝ) (u p : ℝ → ℝ) : Prop
```

Definition:

```lean
structure TailWave (U : ℝ → ℝ) (l : ℕ) (k R : ℝ) (u p : ℝ → ℝ) : Prop where
  hasDerivAt : ∀ r, R ≤ r → HasDerivAt u (p r) r
  ac : ∀ b, R ≤ b → AbsolutelyContinuousOnInterval p R b
  eq : ∀ᵐ r, R < r → HasDerivAt p ((l * (l + 1) / r ^ 2 + (U r - k ^ 2)) * u r) r
  ne : ∀ r, R ≤ r → u r ≠ 0 ∨ p r ≠ 0
```

### `PhyslibColdAtoms.Scattering.sFactor`

The factor of `ŝ_l(kr)`.

```lean
def PhyslibColdAtoms.Scattering.sFactor (l : ℕ) (k : ℝ) (u p : ℝ → ℝ) (r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def sFactor (l : ℕ) (k : ℝ) (u p : ℝ → ℝ) (r : ℝ) : ℝ :=
  (p r * freeC l (k * r) - u r * (k * freeC' l (k * r))) / k
```

### `PhyslibColdAtoms.Scattering.cFactor`

The factor of `ĉ_l(kr)`.

```lean
def PhyslibColdAtoms.Scattering.cFactor (l : ℕ) (k : ℝ) (u p : ℝ → ℝ) (r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def cFactor (l : ℕ) (k : ℝ) (u p : ℝ → ℝ) (r : ℝ) : ℝ :=
  -((p r * freeS l (k * r) - u r * (k * freeS' l (k * r))) / k)
```

### `PhyslibColdAtoms.Scattering.flow`

The amplitude `(B/k)/(A - iB)` of the potential up to `r`.

```lean
def PhyslibColdAtoms.Scattering.flow (l : ℕ) (k : ℝ) (u p : ℝ → ℝ) (r : ℝ) : ℂ
```

Definition:

```lean
noncomputable def flow (l : ℕ) (k : ℝ) (u p : ℝ → ℝ) (r : ℝ) : ℂ :=
  (cFactor l k u p r / k : ℝ) / (sFactor l k u p r - Complex.I * cFactor l k u p r)
```

### `PhyslibColdAtoms.Scattering.eq_freeMix`

```lean
theorem PhyslibColdAtoms.Scattering.eq_freeMix (l : ℕ) {k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) (u p : ℝ → ℝ) :
  u r =
      PhyslibColdAtoms.Scattering.freeMix l (PhyslibColdAtoms.Scattering.sFactor l k u p r)
        (PhyslibColdAtoms.Scattering.cFactor l k u p r) (k * r) ∧
    p r =
      k *
        PhyslibColdAtoms.Scattering.freeMix' l (PhyslibColdAtoms.Scattering.sFactor l k u p r)
          (PhyslibColdAtoms.Scattering.cFactor l k u p r) (k * r)
```

Hypotheses:

- `hk : k ≠ 0`
- `hr : r ≠ 0`

## A. Two functions that push each other up

### `PhyslibColdAtoms.Scattering.pair_nonneg`

If `v' = α y + δ v` and `y' = β v + ε y` with coefficients between `0` and `K` and both start
`≥ 0`, both stay `≥ 0`.

```lean
theorem PhyslibColdAtoms.Scattering.pair_nonneg {v y α β «δ» ε : ℝ → ℝ} {a b K : ℝ} (hK : 0 ≤ K)
  (cv : AbsolutelyContinuousOnInterval v a b) (cy : AbsolutelyContinuousOnInterval y a b)
  (dv : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt v (α r * y r + «δ» r * v r) r)
  (dy : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt y (β r * v r + ε r * y r) r)
  (hα : ∀ r ∈ Set.Ioo a b, 0 ≤ α r ∧ α r ≤ K) (hδ : ∀ r ∈ Set.Ioo a b, 0 ≤ «δ» r ∧ «δ» r ≤ K)
  (hβ : ∀ r ∈ Set.Ioo a b, 0 ≤ β r ∧ β r ≤ K) (hε : ∀ r ∈ Set.Ioo a b, 0 ≤ ε r ∧ ε r ≤ K)
  (h0 : 0 ≤ v a) (h1 : 0 ≤ y a) (r : ℝ) : r ∈ Set.Icc a b → 0 ≤ v r ∧ 0 ≤ y r
```

Hypotheses:

- `hK : 0 ≤ K`
- `cv : AbsolutelyContinuousOnInterval v a b`
- `cy : AbsolutelyContinuousOnInterval y a b`
- `dv : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt v (α r * y r + «δ» r * v r) r`
- `dy : ∀ᵐ (r : ℝ), r ∈ Set.Ioo a b → HasDerivAt y (β r * v r + ε r * y r) r`
- `hα : ∀ r ∈ Set.Ioo a b, 0 ≤ α r ∧ α r ≤ K`
- `hδ : ∀ r ∈ Set.Ioo a b, 0 ≤ «δ» r ∧ «δ» r ≤ K`
- `hβ : ∀ r ∈ Set.Ioo a b, 0 ≤ β r ∧ β r ≤ K`
- `hε : ∀ r ∈ Set.Ioo a b, 0 ≤ ε r ∧ ε r ≤ K`
- `h0 : 0 ≤ v a`
- `h1 : 0 ≤ y a`
- `r ∈ Set.Icc a b`

### `PhyslibColdAtoms.Scattering.ac_inv`

The inverse of a positive absolutely continuous function.

```lean
theorem PhyslibColdAtoms.Scattering.ac_inv {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
  (hpos : ∀ x ∈ Set.uIcc a b, 0 < f x) : AbsolutelyContinuousOnInterval (fun x => (f x)⁻¹) a b
```

Hypotheses:

- `hf : AbsolutelyContinuousOnInterval f a b`
- `hpos : ∀ x ∈ Set.uIcc a b, 0 < f x`

### `PhyslibColdAtoms.Scattering.TailWave.neg`

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.neg {U u p : ℝ → ℝ} {l : ℕ} {k R : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) :
  PhyslibColdAtoms.Scattering.TailWave U l k R (fun r => -u r) fun r => -p r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`

### `PhyslibColdAtoms.Scattering.TailWave.ac_slope`

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.ac_slope {U u p : ℝ → ℝ} {l : ℕ} {k R : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) {a b : ℝ} (ha : R ≤ a) (hab : a ≤ b) :
  AbsolutelyContinuousOnInterval p a b
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `ha : R ≤ a`
- `hab : a ≤ b`

### `PhyslibColdAtoms.Scattering.TailWave.ac_value`

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.ac_value {U u p : ℝ → ℝ} {l : ℕ} {k R : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) {a b : ℝ} (ha : R ≤ a) (hab : a ≤ b) :
  AbsolutelyContinuousOnInterval u a b
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `ha : R ≤ a`
- `hab : a ≤ b`

## B. The amplitude along the tail

### `PhyslibColdAtoms.Scattering.TailWave.factors_pos`

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.factors_pos {U u p : ℝ → ℝ} {l : ℕ} {k R : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) (hk : 0 < k) (hR : 0 < R) {r : ℝ}
  (hr : R ≤ r) :
  0 <
    PhyslibColdAtoms.Scattering.sFactor l k u p r ^ 2 +
      PhyslibColdAtoms.Scattering.cFactor l k u p r ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `hk : 0 < k`
- `hR : 0 < R`
- `hr : R ≤ r`

### `PhyslibColdAtoms.Scattering.TailWave.factors_deriv`

The two factors are absolutely continuous and change by `U u ĉ/k` and `-U u ŝ/k`.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.factors_deriv {U u p : ℝ → ℝ} {l : ℕ} {k R : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) (hk : 0 < k) (hR : 0 < R) {a b : ℝ}
  (ha : R ≤ a) (hab : a ≤ b) :
  (AbsolutelyContinuousOnInterval (PhyslibColdAtoms.Scattering.sFactor l k u p) a b ∧
      AbsolutelyContinuousOnInterval (PhyslibColdAtoms.Scattering.cFactor l k u p) a b) ∧
    ∀ᵐ (r : ℝ),
      r ∈ Set.Ioo a b →
        HasDerivAt (PhyslibColdAtoms.Scattering.sFactor l k u p)
            (U r * u r * PhyslibColdAtoms.Scattering.freeC l (k * r) / k) r ∧
          HasDerivAt (PhyslibColdAtoms.Scattering.cFactor l k u p)
            (-(U r * u r * PhyslibColdAtoms.Scattering.freeS l (k * r) / k)) r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `hk : 0 < k`
- `hR : 0 < R`
- `ha : R ≤ a`
- `hab : a ≤ b`

### `PhyslibColdAtoms.Scattering.TailWave.norm_flow_sub_le`

**The change of the amplitude along a tail** is at most `∫ |U| u²/(k²(A² + B²)) dr`; stated with
any integrable bound `G` of the integrand.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.norm_flow_sub_le {U u p : ℝ → ℝ} {l : ℕ} {k R : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) (hk : 0 < k) (hR : 0 < R) {a b : ℝ}
  (ha : R ≤ a) (hab : a ≤ b) {G : ℝ → ℝ} (hG : IntervalIntegrable G MeasureTheory.volume a b)
  (hle :
    ∀ r ∈ Set.Ioo a b,
      |U r| * u r ^ 2 ≤
        G r *
          (k ^ 2 *
            (PhyslibColdAtoms.Scattering.sFactor l k u p r ^ 2 +
              PhyslibColdAtoms.Scattering.cFactor l k u p r ^ 2))) :
  ‖PhyslibColdAtoms.Scattering.flow l k u p b - PhyslibColdAtoms.Scattering.flow l k u p a‖ ≤
    ∫ (r : ℝ) in a..b, G r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `hk : 0 < k`
- `hR : 0 < R`
- `ha : R ≤ a`
- `hab : a ≤ b`
- `hG : IntervalIntegrable G MeasureTheory.volume a b`
- `hle : ∀ r ∈ Set.Ioo a b, |U r| * u r ^ 2 ≤ G r * (k ^ 2 * (PhyslibColdAtoms.Scattering.sFactor l k u p r ^ 2 + PhyslibColdAtoms.Scattering.cFactor l k u p r ^ 2))`

## C. Growth persists

### `PhyslibColdAtoms.Scattering.TailWave.sign_cases`

One of `(u, p)` and `(-u, -p)` starts with both signs right.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.sign_cases {c₀ u₀ p₀ R : ℝ} (hR : 0 < R)
  (hg : c₀ * u₀ ^ 2 ≤ u₀ * (R * p₀)) :
  0 ≤ u₀ ∧ 0 ≤ R * p₀ - c₀ * u₀ ∨ 0 ≤ -u₀ ∧ 0 ≤ R * -p₀ - c₀ * -u₀
```

Hypotheses:

- `hR : 0 < R`
- `hg : c₀ * u₀ ^ 2 ≤ u₀ * (R * p₀)`

### `PhyslibColdAtoms.Scattering.TailWave.grows_of`

`r p - c u` and `u` push each other up while `r²W + c(1-c) ≥ 0`.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.grows_of {U u p : ℝ → ℝ} {l : ℕ} {k R : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) (hR : 0 < R)
  (hU : ∀ (r : ℝ), R < r → r ^ 2 * |U r| ≤ 1 / 4) {c₀ a b : ℝ} (hc : 0 ≤ c₀) (hc1 : c₀ ≤ 1)
  (ha : R ≤ a) (hW : ∀ r ∈ Set.Ioo a b, 0 ≤ ↑l * (↑l + 1) + r ^ 2 * (U r - k ^ 2) + c₀ * (1 - c₀))
  (hg : c₀ * u a ^ 2 ≤ u a * (a * p a)) (r : ℝ) : r ∈ Set.Icc a b → c₀ * u r ^ 2 ≤ u r * (r * p r)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `hR : 0 < R`
- `hU : ∀ (r : ℝ), R < r → r ^ 2 * |U r| ≤ 1 / 4`
- `hc : 0 ≤ c₀`
- `hc1 : c₀ ≤ 1`
- `ha : R ≤ a`
- `hW : ∀ r ∈ Set.Ioo a b, 0 ≤ ↑l * (↑l + 1) + r ^ 2 * (U r - k ^ 2) + c₀ * (1 - c₀)`
- `hg : c₀ * u a ^ 2 ≤ u a * (a * p a)`
- `r ∈ Set.Icc a b`

### `PhyslibColdAtoms.Scattering.TailWave.grows_near`

**While `kr ≤ 1`** a wave with `l ≥ 1` keeps `r u'/u ≥ 1`.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.grows_near {U u p : ℝ → ℝ} {l : ℕ} {k R : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) (hR : 0 < R)
  (hU : ∀ (r : ℝ), R < r → r ^ 2 * |U r| ≤ 1 / 4) (hl : 1 ≤ l) (hk : 0 ≤ k)
  (hg : u R ^ 2 ≤ u R * (R * p R)) {r : ℝ} (hr : R ≤ r) (hkr : k * r ≤ 1) :
  u r ^ 2 ≤ u r * (r * p r)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `hR : 0 < R`
- `hU : ∀ (r : ℝ), R < r → r ^ 2 * |U r| ≤ 1 / 4`
- `hl : 1 ≤ l`
- `hk : 0 ≤ k`
- `hg : u R ^ 2 ≤ u R * (R * p R)`
- `hr : R ≤ r`
- `hkr : k * r ≤ 1`

### `PhyslibColdAtoms.Scattering.TailWave.grows_far`

**Before the turning point** `(kr)² ≤ l(l+1)` a wave that grows does not turn round.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.grows_far {U u p : ℝ → ℝ} {l : ℕ} {k R : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) (hR : 0 < R)
  (hU : ∀ (r : ℝ), R < r → r ^ 2 * |U r| ≤ 1 / 4) {a : ℝ} (ha : R ≤ a)
  (hg : u a ^ 2 ≤ u a * (a * p a)) {r : ℝ} (hr : a ≤ r) (hk : 0 ≤ k)
  (hkr : (k * r) ^ 2 ≤ ↑l * (↑l + 1)) : 0 ≤ u r * p r
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `hR : 0 < R`
- `hU : ∀ (r : ℝ), R < r → r ^ 2 * |U r| ≤ 1 / 4`
- `ha : R ≤ a`
- `hg : u a ^ 2 ≤ u a * (a * p a)`
- `hr : a ≤ r`
- `hk : 0 ≤ k`
- `hkr : (k * r) ^ 2 ≤ ↑l * (↑l + 1)`

## D. A tail `|U| ≤ D/r⁶`

### `PhyslibColdAtoms.Scattering.TailWave.nearC`

The constant for `kr ≤ 1`.

```lean
def PhyslibColdAtoms.Scattering.TailWave.nearC (l : ℕ) : ℝ
```

Definition:

```lean
noncomputable def nearC (l : ℕ) : ℝ := 25 / 4 / ((2 * l + 1)‼ : ℕ) ^ 2
```

### `PhyslibColdAtoms.Scattering.TailWave.farC`

The constant for `kr ≥ 1`.

```lean
def PhyslibColdAtoms.Scattering.TailWave.farC (l : ℕ) : ℝ
```

Definition:

```lean
noncomputable def farC (l : ℕ) : ℝ := 320 / Real.sqrt (l * (l + 1)) ^ 3
```

### `PhyslibColdAtoms.Scattering.TailWave.nearC_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.nearC_nonneg (l : ℕ) :
  0 ≤ PhyslibColdAtoms.Scattering.TailWave.nearC l
```

### `PhyslibColdAtoms.Scattering.TailWave.farC_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.farC_nonneg (l : ℕ) :
  0 ≤ PhyslibColdAtoms.Scattering.TailWave.farC l
```

### `PhyslibColdAtoms.Scattering.TailWave.tail_small`

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.tail_small {U : ℝ → ℝ} {R D : ℝ} (hR : 0 < R)
  (hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6) (hDR : 4 * D ≤ R ^ 4) (r : ℝ) (hr : R < r) :
  r ^ 2 * |U r| ≤ 1 / 4
```

Hypotheses:

- `hR : 0 < R`
- `hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6`
- `hDR : 4 * D ≤ R ^ 4`
- `hr : R < r`

### `PhyslibColdAtoms.Scattering.TailWave.grows_at`

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.grows_at {U u p : ℝ → ℝ} {l : ℕ} {k R D : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) (hR : 0 < R)
  (hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6) (hDR : 4 * D ≤ R ^ 4) (hl : 1 ≤ l)
  (hg : u R ^ 2 ≤ u R * (R * p R)) (hk : 0 ≤ k) {r : ℝ} (hr : R ≤ r) (hkr : k * r ≤ 1) :
  u r ^ 2 ≤ u r * (r * p r)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `hR : 0 < R`
- `hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6`
- `hDR : 4 * D ≤ R ^ 4`
- `hl : 1 ≤ l`
- `hg : u R ^ 2 ≤ u R * (R * p R)`
- `hk : 0 ≤ k`
- `hr : R ≤ r`
- `hkr : k * r ≤ 1`

### `PhyslibColdAtoms.Scattering.TailWave.sq_near`

The size of the wave for `kr ≤ 1`.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.sq_near {U u p : ℝ → ℝ} {l : ℕ} {k R D : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) (hk : 0 < k) (hR : 0 < R)
  (hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6) (hDR : 4 * D ≤ R ^ 4) (hl : 1 ≤ l)
  (hg : u R ^ 2 ≤ u R * (R * p R)) {r : ℝ} (hr : R ≤ r) (hkr : k * r ≤ 1) :
  u r ^ 2 ≤
    PhyslibColdAtoms.Scattering.TailWave.nearC l * (k * r) ^ (2 * l + 2) *
      (PhyslibColdAtoms.Scattering.sFactor l k u p r ^ 2 +
        PhyslibColdAtoms.Scattering.cFactor l k u p r ^ 2)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `hk : 0 < k`
- `hR : 0 < R`
- `hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6`
- `hDR : 4 * D ≤ R ^ 4`
- `hl : 1 ≤ l`
- `hg : u R ^ 2 ≤ u R * (R * p R)`
- `hr : R ≤ r`
- `hkr : k * r ≤ 1`

### `PhyslibColdAtoms.Scattering.TailWave.sq_far`

The size of the wave for `kr ≥ 1`.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.sq_far {U u p : ℝ → ℝ} {l : ℕ} {k R D : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) (hk : 0 < k) (hR : 0 < R) (hkR : k * R ≤ 1)
  (hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6) (hDR : 4 * D ≤ R ^ 4) (hl : 1 ≤ l)
  (hg : u R ^ 2 ≤ u R * (R * p R)) {r : ℝ} (hr : R ≤ r) (hkr : 1 ≤ k * r) :
  u r ^ 2 ≤
    PhyslibColdAtoms.Scattering.TailWave.farC l * (k * r) ^ 4 *
      (PhyslibColdAtoms.Scattering.sFactor l k u p r ^ 2 +
        PhyslibColdAtoms.Scattering.cFactor l k u p r ^ 2)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `hk : 0 < k`
- `hR : 0 < R`
- `hkR : k * R ≤ 1`
- `hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6`
- `hDR : 4 * D ≤ R ^ 4`
- `hl : 1 ≤ l`
- `hg : u R ^ 2 ≤ u R * (R * p R)`
- `hr : R ≤ r`
- `hkr : 1 ≤ k * r`

### `PhyslibColdAtoms.Scattering.TailWave.integral_inv_sq`

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.integral_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (C : ℝ) :
  IntervalIntegrable (fun r => C / r ^ 2) MeasureTheory.volume a b ∧
    ∫ (r : ℝ) in a..b, C / r ^ 2 = C * (1 / a - 1 / b)
```

Hypotheses:

- `ha : 0 < a`
- `hab : a ≤ b`

### `PhyslibColdAtoms.Scattering.TailWave.weight_le`

From a bound of `u²` to one of `|U| u²`.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.weight_le {U u : ℝ → ℝ} {k D r E N : ℝ} (hr : 0 < r)
  (hUr : |U r| ≤ D / r ^ 6) (hu : u r ^ 2 ≤ E * N) (hk : 0 < k) :
  |U r| * u r ^ 2 ≤ D * E / (r ^ 6 * k ^ 2) * (k ^ 2 * N)
```

Hypotheses:

- `hr : 0 < r`
- `hUr : |U r| ≤ D / r ^ 6`
- `hu : u r ^ 2 ≤ E * N`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.TailWave.norm_flow_near_le`

The change for `kr ≤ 1`, for `l ≥ 1`.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.norm_flow_near_le {U u p : ℝ → ℝ} {l : ℕ} {k R D : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) (hk : 0 < k) (hR : 0 < R)
  (hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6) (hDR : 4 * D ≤ R ^ 4) (hl : 1 ≤ l)
  (hg : u R ^ 2 ≤ u R * (R * p R)) {a b : ℝ} (ha : R ≤ a) (hab : a ≤ b) (hb : k * b ≤ 1) :
  ‖PhyslibColdAtoms.Scattering.flow l k u p b - PhyslibColdAtoms.Scattering.flow l k u p a‖ ≤
    D * PhyslibColdAtoms.Scattering.TailWave.nearC l * k ^ 2 * (1 / a - 1 / b)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `hk : 0 < k`
- `hR : 0 < R`
- `hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6`
- `hDR : 4 * D ≤ R ^ 4`
- `hl : 1 ≤ l`
- `hg : u R ^ 2 ≤ u R * (R * p R)`
- `ha : R ≤ a`
- `hab : a ≤ b`
- `hb : k * b ≤ 1`

### `PhyslibColdAtoms.Scattering.TailWave.norm_flow_near_le_two`

The change for `kr ≤ 1`, for `l ≥ 2`: one more power of `k`.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.norm_flow_near_le_two {U u p : ℝ → ℝ} {l : ℕ} {k R D : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) (hk : 0 < k) (hR : 0 < R)
  (hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6) (hDR : 4 * D ≤ R ^ 4) (hl : 1 ≤ l)
  (hg : u R ^ 2 ≤ u R * (R * p R)) (hl2 : 2 ≤ l) {a b : ℝ} (ha : R ≤ a) (hab : a ≤ b)
  (hb : k * b ≤ 1) :
  ‖PhyslibColdAtoms.Scattering.flow l k u p b - PhyslibColdAtoms.Scattering.flow l k u p a‖ ≤
    D * PhyslibColdAtoms.Scattering.TailWave.nearC l * k ^ 4 * (b - a)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `hk : 0 < k`
- `hR : 0 < R`
- `hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6`
- `hDR : 4 * D ≤ R ^ 4`
- `hl : 1 ≤ l`
- `hg : u R ^ 2 ≤ u R * (R * p R)`
- `hl2 : 2 ≤ l`
- `ha : R ≤ a`
- `hab : a ≤ b`
- `hb : k * b ≤ 1`

### `PhyslibColdAtoms.Scattering.TailWave.norm_flow_far_le`

The change for `kr ≥ 1`.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.norm_flow_far_le {U u p : ℝ → ℝ} {l : ℕ} {k R D : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) (hk : 0 < k) (hR : 0 < R) (hkR : k * R ≤ 1)
  (hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6) (hDR : 4 * D ≤ R ^ 4) (hl : 1 ≤ l)
  (hg : u R ^ 2 ≤ u R * (R * p R)) {a b : ℝ} (ha : R ≤ a) (hab : a ≤ b) (hka : 1 ≤ k * a) :
  ‖PhyslibColdAtoms.Scattering.flow l k u p b - PhyslibColdAtoms.Scattering.flow l k u p a‖ ≤
    D * PhyslibColdAtoms.Scattering.TailWave.farC l * k ^ 2 * (1 / a - 1 / b)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `hk : 0 < k`
- `hR : 0 < R`
- `hkR : k * R ≤ 1`
- `hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6`
- `hDR : 4 * D ≤ R ^ 4`
- `hl : 1 ≤ l`
- `hg : u R ^ 2 ≤ u R * (R * p R)`
- `ha : R ≤ a`
- `hab : a ≤ b`
- `hka : 1 ≤ k * a`

### `PhyslibColdAtoms.Scattering.TailWave.tail_const_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.tail_const_nonneg {U : ℝ → ℝ} {R D : ℝ} (hR : 0 < R)
  (hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6) : 0 ≤ D
```

Hypotheses:

- `hR : 0 < R`
- `hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6`

### `PhyslibColdAtoms.Scattering.TailWave.norm_flow_le`

**The change of the amplitude beyond `a`** for `|U| ≤ D/r⁶`, for `l ≥ 1` and any `a ≥ R`.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.norm_flow_le {U u p : ℝ → ℝ} {l : ℕ} {k R D : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) (hk : 0 < k) (hR : 0 < R) (hkR : k * R ≤ 1)
  (hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6) (hDR : 4 * D ≤ R ^ 4) (hl : 1 ≤ l)
  (hg : u R ^ 2 ≤ u R * (R * p R)) {a b : ℝ} (ha : R ≤ a) (hab : a ≤ b) :
  ‖PhyslibColdAtoms.Scattering.flow l k u p b - PhyslibColdAtoms.Scattering.flow l k u p a‖ ≤
    D * k ^ 2 *
      (PhyslibColdAtoms.Scattering.TailWave.nearC l / a +
        PhyslibColdAtoms.Scattering.TailWave.farC l * k)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `hk : 0 < k`
- `hR : 0 < R`
- `hkR : k * R ≤ 1`
- `hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6`
- `hDR : 4 * D ≤ R ^ 4`
- `hl : 1 ≤ l`
- `hg : u R ^ 2 ≤ u R * (R * p R)`
- `ha : R ≤ a`
- `hab : a ≤ b`

### `PhyslibColdAtoms.Scattering.TailWave.norm_flow_le_two`

**For `l ≥ 2`** the whole tail changes the amplitude by at most a constant times `D k³`.

```lean
theorem PhyslibColdAtoms.Scattering.TailWave.norm_flow_le_two {U u p : ℝ → ℝ} {l : ℕ} {k R D : ℝ}
  (h : PhyslibColdAtoms.Scattering.TailWave U l k R u p) (hk : 0 < k) (hR : 0 < R) (hkR : k * R ≤ 1)
  (hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6) (hDR : 4 * D ≤ R ^ 4) (hl : 1 ≤ l)
  (hg : u R ^ 2 ≤ u R * (R * p R)) (hl2 : 2 ≤ l) {b : ℝ} (hb : R ≤ b) :
  ‖PhyslibColdAtoms.Scattering.flow l k u p b - PhyslibColdAtoms.Scattering.flow l k u p R‖ ≤
    D * k ^ 3 *
      (PhyslibColdAtoms.Scattering.TailWave.nearC l + PhyslibColdAtoms.Scattering.TailWave.farC l)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.TailWave U l k R u p`
- `hk : 0 < k`
- `hR : 0 < R`
- `hkR : k * R ≤ 1`
- `hD : ∀ (r : ℝ), R < r → |U r| ≤ D / r ^ 6`
- `hDR : 4 * D ≤ R ^ 4`
- `hl : 1 ≤ l`
- `hg : u R ^ 2 ≤ u R * (R * p R)`
- `hl2 : 2 ≤ l`
- `hb : R ≤ b`
