# The partial waves of a potential with a long tail

Module `PhyslibColdAtoms.Scattering.TailWaves`, source [`PhyslibColdAtoms/Scattering/TailWaves.lean`](../../../PhyslibColdAtoms/Scattering/TailWaves.lean).

## Overview

`LongTail` solves the s-wave for a potential with a tail. Here the same is done for every angular
momentum `l`. The wave `radial l k` is the one of the cut potentials up to the cut. Far away it is
again a free wave, `A ŝ_l(kr) + B ĉ_l(kr)`, and `partialAmplitude l k = (B/k)/(A - iB)`.

## Key results

* `radial_eq_cut` : up to the cut, the waves of the cut potential.
* `tendsto_factors` : for a tail `|U| ≤ D/r⁶` the two factors have limits that do not vanish
  together, and `tendsto_radial_sub` : **far away the wave is the free one** with these factors.
  Nothing else is assumed about the potential.
* `tendsto_cut_partialAmplitude` : the amplitudes of the cut potentials tend to that of the whole
  potential, for every `l`.
* `partialAmplitude_zero` : for `l = 0` it is the amplitude of `LongTail`.

## A. The regular solution only sees the potential inside

### `PhyslibColdAtoms.Scattering.gained_congr`

```lean
theorem PhyslibColdAtoms.Scattering.gained_congr {d : ℕ} {W₁ W₂ v₁ v₂ : ℝ → ℝ} {c R r : ℝ}
  (hr : r ∈ Set.Icc c R) (hW : ∀ s ∈ Set.Ioc c R, W₁ s = W₂ s)
  (hv : ∀ s ∈ Set.Icc c R, v₁ s = v₂ s) :
  PhyslibColdAtoms.Scattering.gained d W₁ v₁ c r = PhyslibColdAtoms.Scattering.gained d W₂ v₂ c r
```

Hypotheses:

- `hr : r ∈ Set.Icc c R`
- `hW : ∀ s ∈ Set.Ioc c R, W₁ s = W₂ s`
- `hv : ∀ s ∈ Set.Icc c R, v₁ s = v₂ s`

### `PhyslibColdAtoms.Scattering.regWave_congr`

```lean
theorem PhyslibColdAtoms.Scattering.regWave_congr {d : ℕ} {W₁ W₂ f₀ : ℝ → ℝ} {c R : ℝ}
  (hW : ∀ s ∈ Set.Ioc c R, W₁ s = W₂ s) (r : ℝ) :
  r ∈ Set.Icc c R →
    PhyslibColdAtoms.Scattering.regWave d W₁ c f₀ r =
      PhyslibColdAtoms.Scattering.regWave d W₂ c f₀ r
```

Hypotheses:

- `hW : ∀ s ∈ Set.Ioc c R, W₁ s = W₂ s`
- `r ∈ Set.Icc c R`

### `PhyslibColdAtoms.Scattering.tendsto_limUnder_of_le`

A function that changes by at most `M/a` beyond `a` has a limit.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_limUnder_of_le {F : ℝ → ℝ} {M a₀ : ℝ}
  (hF : ∀ (a b : ℝ), a₀ ≤ a → a ≤ b → |F b - F a| ≤ M / a) :
  Filter.Tendsto F Filter.atTop (nhds (Filter.atTop.limUnder F))
```

Hypotheses:

- `hF : ∀ (a b : ℝ), a₀ ≤ a → a ≤ b → |F b - F a| ≤ M / a`

### `PhyslibColdAtoms.Scattering.LongTail.regStart_cut`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.regStart_cut (L : PhyslibColdAtoms.Scattering.LongTail) {R : ℝ}
  (hR : L.core ≤ R) (d : ℕ) : (L.cut L.core ⋯).regStart d = (L.cut R hR).regStart d
```

Hypotheses:

- `hR : L.core ≤ R`

### `PhyslibColdAtoms.Scattering.LongTail.slopeStart_cut`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.slopeStart_cut (L : PhyslibColdAtoms.Scattering.LongTail)
  {R : ℝ} (hR : L.core ≤ R) : (L.cut L.core ⋯).slopeStart = (L.cut R hR).slopeStart
```

Hypotheses:

- `hR : L.core ≤ R`

### `PhyslibColdAtoms.Scattering.LongTail.regular`

The radial part `v = u/r^{l+1}` with `d = 2l + 2`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.regular (L : PhyslibColdAtoms.Scattering.LongTail) (d : ℕ)
  (k : ℝ) : ℝ → ℝ
```

Definition:

```lean
noncomputable def regular (d : ℕ) (k : ℝ) : ℝ → ℝ :=
  regWave d (L.coeff k) L.core ((L.cut L.core le_rfl).regStart d)
```

### `PhyslibColdAtoms.Scattering.LongTail.flux`

`rᵈ v'(r)`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.flux (L : PhyslibColdAtoms.Scattering.LongTail) (d : ℕ)
  (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def flux (d : ℕ) (k r : ℝ) : ℝ :=
  (L.cut L.core le_rfl).slopeStart + gained d (L.coeff k) (L.regular d k) L.core r
```

### `PhyslibColdAtoms.Scattering.LongTail.radial`

**The partial wave** `u_l(r)` of the potential with its tail.

```lean
def PhyslibColdAtoms.Scattering.LongTail.radial (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def radial (l : ℕ) (k r : ℝ) : ℝ := r ^ (l + 1) * L.regular (2 * l + 2) k r
```

### `PhyslibColdAtoms.Scattering.LongTail.radialSlope`

Its slope.

```lean
def PhyslibColdAtoms.Scattering.LongTail.radialSlope (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def radialSlope (l : ℕ) (k r : ℝ) : ℝ :=
  (l + 1) * r ^ l * L.regular (2 * l + 2) k r + L.flux (2 * l + 2) k r / r ^ (l + 1)
```

### `PhyslibColdAtoms.Scattering.LongTail.radial_eq_cut`

**Up to the cut** the partial waves are those of the cut potential.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.radial_eq_cut {L : PhyslibColdAtoms.Scattering.LongTail}
  {R : ℝ} (hR : L.core ≤ R) (l : ℕ) (k : ℝ) {r : ℝ} (hr : r ∈ Set.Icc L.core R) :
  L.radial l k r = (L.cut R hR).radial l k r ∧ L.radialSlope l k r = (L.cut R hR).radialSlope l k r
```

Hypotheses:

- `hR : L.core ≤ R`
- `hr : r ∈ Set.Icc L.core R`

### `PhyslibColdAtoms.Scattering.LongTail.tailWave`

The partial wave beyond any `R > core`, in the form of `AmplitudeFlow`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tailWave (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k : ℝ) {R : ℝ} (hR : L.core < R) :
  PhyslibColdAtoms.Scattering.TailWave L.U l k R (L.radial l k) (L.radialSlope l k)
```

Hypotheses:

- `hR : L.core < R`

### `PhyslibColdAtoms.Scattering.LongTail.sineFactor`

The two factors at the distance `r`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.sineFactor (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k : ℝ) : ℝ → ℝ
```

Definition:

```lean
noncomputable def sineFactor (l : ℕ) (k : ℝ) : ℝ → ℝ :=
  sFactor l k (L.radial l k) (L.radialSlope l k)
```

### `PhyslibColdAtoms.Scattering.LongTail.cosineFactor`

The factor of `ĉ_l`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.cosineFactor (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k : ℝ) : ℝ → ℝ
```

Definition:

```lean
noncomputable def cosineFactor (l : ℕ) (k : ℝ) : ℝ → ℝ :=
  cFactor l k (L.radial l k) (L.radialSlope l k)
```

### `PhyslibColdAtoms.Scattering.LongTail.factors_eq_cut`

They are the coefficients of the cut potential.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.factors_eq_cut {L : PhyslibColdAtoms.Scattering.LongTail}
  {R : ℝ} (hR : L.core ≤ R) (l : ℕ) (k : ℝ) :
  L.sineFactor l k R = (L.cut R hR).waveCos l k ∧ L.cosineFactor l k R = (L.cut R hR).waveSin l k
```

Hypotheses:

- `hR : L.core ≤ R`

### `PhyslibColdAtoms.Scattering.LongTail.flow_eq_cut`

The amplitude along the tail is the one of the cut potential.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.flow_eq_cut (L : PhyslibColdAtoms.Scattering.LongTail) {R : ℝ}
  (hR : L.core ≤ R) (l : ℕ) (k : ℝ) :
  PhyslibColdAtoms.Scattering.flow l k (L.radial l k) (L.radialSlope l k) R =
    (L.cut R hR).partialAmplitude l k
```

Hypotheses:

- `hR : L.core ≤ R`

## B. Far away

### `PhyslibColdAtoms.Scattering.LongTail.farSin`

The factor of `ŝ_l` far away.

```lean
def PhyslibColdAtoms.Scattering.LongTail.farSin (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def farSin (l : ℕ) (k : ℝ) : ℝ := limUnder atTop (L.sineFactor l k)
```

### `PhyslibColdAtoms.Scattering.LongTail.farCos`

The factor of `ĉ_l` far away.

```lean
def PhyslibColdAtoms.Scattering.LongTail.farCos (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k : ℝ) : ℝ
```

Definition:

```lean
noncomputable def farCos (l : ℕ) (k : ℝ) : ℝ := limUnder atTop (L.cosineFactor l k)
```

### `PhyslibColdAtoms.Scattering.LongTail.partialAmplitude`

**The partial amplitude** of the whole potential.

```lean
def PhyslibColdAtoms.Scattering.LongTail.partialAmplitude (L : PhyslibColdAtoms.Scattering.LongTail)
  (l : ℕ) (k : ℝ) : ℂ
```

Definition:

```lean
noncomputable def partialAmplitude (l : ℕ) (k : ℝ) : ℂ :=
  (L.farCos l k / k : ℝ) / (L.farSin l k - Complex.I * L.farCos l k)
```

### `PhyslibColdAtoms.Scattering.LongTail.exists_free_bound`

The free waves are bounded far away.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_free_bound (l : ℕ) :
  ∃ x₀,
    0 < x₀ ∧
      ∀ (x : ℝ),
        x₀ ≤ x →
          |PhyslibColdAtoms.Scattering.freeS l x| ≤ 2 ∧ |PhyslibColdAtoms.Scattering.freeC l x| ≤ 2
```

### `PhyslibColdAtoms.Scattering.LongTail.factor_change`

Beyond the distance `a₀` both factors change little: by at most `16D/(ka)` times their size at
`a`. The distance depends on `k` only through `x₀/k` and `16D/k`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.factor_change {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ)
  {x₀ a₀ : ℝ}
  (hb :
    ∀ (x : ℝ),
      x₀ ≤ x →
        |PhyslibColdAtoms.Scattering.freeS l x| ≤ 2 ∧ |PhyslibColdAtoms.Scattering.freeC l x| ≤ 2)
  (hRa : R ≤ a₀) (ha1 : 1 ≤ a₀) (hxa : x₀ / k ≤ a₀) (hCa : 2 * (8 * D / k) ≤ a₀) {a b : ℝ}
  (ha : a₀ ≤ a) (hab : a ≤ b) :
  |L.sineFactor l k b - L.sineFactor l k a| + |L.cosineFactor l k b - L.cosineFactor l k a| ≤
    2 * (8 * D / k) / a * (|L.sineFactor l k a| + |L.cosineFactor l k a|)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `hb : ∀ (x : ℝ), x₀ ≤ x → |PhyslibColdAtoms.Scattering.freeS l x| ≤ 2 ∧ |PhyslibColdAtoms.Scattering.freeC l x| ≤ 2`
- `hRa : R ≤ a₀`
- `ha1 : 1 ≤ a₀`
- `hxa : x₀ / k ≤ a₀`
- `hCa : 2 * (8 * D / k) ≤ a₀`
- `ha : a₀ ≤ a`
- `hab : a ≤ b`

### `PhyslibColdAtoms.Scattering.LongTail.exists_factor_change`

Beyond some distance both factors change little: by at most `K/a` times their size at `a`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_factor_change {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ) :
  ∃ a₀ K,
    R ≤ a₀ ∧
      0 < a₀ ∧
        0 ≤ K ∧
          ∀ (a b : ℝ),
            a₀ ≤ a →
              a ≤ b →
                |L.sineFactor l k b - L.sineFactor l k a| +
                    |L.cosineFactor l k b - L.cosineFactor l k a| ≤
                  K / a * (|L.sineFactor l k a| + |L.cosineFactor l k a|)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_factors`

**The two factors have limits**, and these do not vanish together.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_factors {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ) :
  Filter.Tendsto (L.sineFactor l k) Filter.atTop (nhds (L.farSin l k)) ∧
    Filter.Tendsto (L.cosineFactor l k) Filter.atTop (nhds (L.farCos l k)) ∧
      (L.farSin l k ≠ 0 ∨ L.farCos l k ≠ 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_radial_sub`

**Far away the wave is the free one**, `A ŝ_l(kr) + B ĉ_l(kr)`, for every `l`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_radial_sub {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ) :
  Filter.Tendsto
    (fun r =>
      L.radial l k r -
        (L.farSin l k * PhyslibColdAtoms.Scattering.freeS l (k * r) +
          L.farCos l k * PhyslibColdAtoms.Scattering.freeC l (k * r)))
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_flow`

**Cutting the tail off is allowed in every partial wave**: the amplitudes of the cut potentials
tend to the one of the whole potential.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_flow {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ) :
  Filter.Tendsto (PhyslibColdAtoms.Scattering.flow l k (L.radial l k) (L.radialSlope l k))
    Filter.atTop (nhds (L.partialAmplitude l k))
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.partialAmplitude_zero`

For `l = 0` this is the amplitude of `LongTail`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.partialAmplitude_zero
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) :
  L.partialAmplitude 0 k = L.amplitude k
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
