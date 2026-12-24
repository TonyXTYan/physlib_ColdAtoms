# How fast each partial wave takes its final form

Module `PhyslibColdAtoms.Scattering.ScatteredRate`, source [`PhyslibColdAtoms/Scattering/ScatteredRate.lean`](../../../PhyslibColdAtoms/Scattering/ScatteredRate.lean).

## Overview

The scattered part `S` of a partial wave, the wave minus the free one, solves `S'' + k²S = Q` with a
source `Q` that falls as `1/r²`. So it reaches its final form `f_l e^{ikr}` at the rate `1/r`
(`OutgoingRate`). The bounds hold for all wave numbers of a range at once. For the high waves they
fall as `1/σ⁷` in size and as `1/σ³` in the rate, where `σ² ≈ l`.

## Key results

* `LongTail.outPart_solves` : the equation of the scattered part.
* `LongTail.scatteredPart_rate` : **the rate for one wave** from a bound on its source.
* `LongTail.exists_high_rate`, `LongTail.exists_high_near` : the high waves.
* `LongTail.exists_low_rate` : any one wave.

## Hypotheses

Those of `WaveFarAway`, for wave numbers `0 < k₁ ≤ k ≤ k₂`.

### `PhyslibColdAtoms.Scattering.LongTail.outPart`

The scattered part of the wave `l`: the wave minus the free one.

```lean
def PhyslibColdAtoms.Scattering.LongTail.outPart (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k r : ℝ) : ℂ
```

Definition:

```lean
noncomputable def outPart (l : ℕ) (k r : ℝ) : ℂ :=
  Complex.I ^ l * (L.radial l k r / L.farFactor l k - freeS l (k * r)) / k
```

### `PhyslibColdAtoms.Scattering.LongTail.outSlope`

Its slope.

```lean
def PhyslibColdAtoms.Scattering.LongTail.outSlope (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k r : ℝ) : ℂ
```

Definition:

```lean
noncomputable def outSlope (l : ℕ) (k r : ℝ) : ℂ :=
  Complex.I ^ l * (L.radialSlope l k r / L.farFactor l k - k * freeS' l (k * r)) / k
```

### `PhyslibColdAtoms.Scattering.LongTail.outSource`

What drives it: the centrifugal term, and the potential times the whole wave.

```lean
def PhyslibColdAtoms.Scattering.LongTail.outSource (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (k r : ℝ) : ℂ
```

Definition:

```lean
noncomputable def outSource (l : ℕ) (k r : ℝ) : ℂ :=
  (l * (l + 1) / r ^ 2 : ℝ) * L.outPart l k r +
    Complex.I ^ l * ((L.U r * L.radial l k r : ℝ) : ℂ) / L.farFactor l k / k
```

### `PhyslibColdAtoms.Scattering.LongTail.scatteredPart_eq`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.scatteredPart_eq (L : PhyslibColdAtoms.Scattering.LongTail)
  (l : ℕ) (k r : ℝ) :
  L.scatteredPart l k r = L.outPart l k r * Complex.exp (-(Complex.I * ↑(k * r)))
```

### `PhyslibColdAtoms.Scattering.LongTail.norm_scatteredPart`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.norm_scatteredPart (L : PhyslibColdAtoms.Scattering.LongTail)
  (l : ℕ) (k r : ℝ) : ‖L.scatteredPart l k r‖ = ‖L.outPart l k r‖
```

### `PhyslibColdAtoms.Scattering.LongTail.ofReal_ac`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.ofReal_ac {f : ℝ → ℝ} {a b : ℝ}
  (hf : AbsolutelyContinuousOnInterval f a b) : AbsolutelyContinuousOnInterval (fun r => ↑(f r)) a b
```

Hypotheses:

- `hf : AbsolutelyContinuousOnInterval f a b`

### `PhyslibColdAtoms.Scattering.LongTail.outPart_solves`

The scattered part solves `S'' + k²S = Q`.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.outPart_solves {L : PhyslibColdAtoms.Scattering.LongTail}
  (l : ℕ) {k r₁ : ℝ} (hk : 0 < k) (hr₁ : L.core < r₁) :
  (∀ (r : ℝ), r₁ ≤ r → HasDerivAt (L.outPart l k) (L.outSlope l k r) r) ∧
    (∀ (b : ℝ), r₁ ≤ b → AbsolutelyContinuousOnInterval (L.outSlope l k) r₁ b) ∧
      ∀ᵐ (r : ℝ),
        r₁ < r → HasDerivAt (L.outSlope l k) (L.outSource l k r - ↑k ^ 2 * L.outPart l k r) r
```

Hypotheses:

- `hk : 0 < k`
- `hr₁ : L.core < r₁`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_outSlope`

Far away the scattered part only goes out.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_outSlope {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ) :
  Filter.Tendsto (fun r => L.outSlope l k r - Complex.I * ↑k * L.outPart l k r) Filter.atTop
    (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.scatteredPart_rate`

**The rate for one wave**, from a bound on its source.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.scatteredPart_rate {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk : 0 < k) (l : ℕ)
  {r₁ M : ℝ} (hr₁ : L.core < r₁) (hM : ∀ (r : ℝ), r₁ < r → ‖L.outSource l k r‖ ≤ M / r ^ 2) {r : ℝ}
  (hr : r₁ ≤ r) : ‖L.scatteredPart l k r - L.partialAmplitude l k‖ ≤ M / (k * r)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`
- `hr₁ : L.core < r₁`
- `hM : ∀ (r : ℝ), r₁ < r → ‖L.outSource l k r‖ ≤ M / r ^ 2`
- `hr : r₁ ≤ r`

## B. The high waves, for all wave numbers of a range at once

### `PhyslibColdAtoms.Scattering.LongTail.exists_high_rate`

The high waves: their size and their distance to the final form.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_high_rate {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁)
  (hk₂ : k₁ ≤ k₂) {r₁ : ℝ} (hr₁ : L.core < r₁) :
  ∃ K,
    0 ≤ K ∧
      ∀ᶠ (l : ℕ) in Filter.atTop,
        ∀ k ∈ Set.Icc k₁ k₂,
          ∀ (r : ℝ),
            r₁ ≤ r →
              ‖L.scatteredPart l k r - L.partialAmplitude l k‖ ≤
                  K * (PhyslibColdAtoms.Scattering.LongTail.rootL l ^ 7)⁻¹ ∧
                ‖L.scatteredPart l k r - L.partialAmplitude l k‖ ≤
                  K * (PhyslibColdAtoms.Scattering.LongTail.rootL l ^ 3)⁻¹ / r
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk₂ : k₁ ≤ k₂`
- `hr₁ : L.core < r₁`

### `PhyslibColdAtoms.Scattering.LongTail.exists_high_near`

The high waves close to the core.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_high_near {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁)
  (hk₂ : k₁ ≤ k₂) {r₁ : ℝ} (hr₁ : L.core < r₁) :
  ∃ K,
    0 ≤ K ∧
      ∀ᶠ (l : ℕ) in Filter.atTop,
        ∀ k ∈ Set.Icc k₁ k₂,
          ∀ (r : ℝ), L.core < r → r ≤ r₁ → ‖L.scatteredPart l k r‖ ≤ K * ((↑l + 1) ^ 9)⁻¹
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk₂ : k₁ ≤ k₂`
- `hr₁ : L.core < r₁`

## C. Any one wave, for all wave numbers of a range at once

### `PhyslibColdAtoms.Scattering.LongTail.exists_low_rate`

One wave: its size and its distance to the final form.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_low_rate {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁)
  (hk₂ : k₁ ≤ k₂) (l : ℕ) {r₁ : ℝ} (hr₁ : L.core < r₁) :
  ∃ K,
    0 ≤ K ∧
      ∀ k ∈ Set.Icc k₁ k₂,
        (∀ (r : ℝ), L.core < r → ‖L.scatteredPart l k r - L.partialAmplitude l k‖ ≤ K) ∧
          ∀ (r : ℝ), r₁ ≤ r → ‖L.scatteredPart l k r - L.partialAmplitude l k‖ ≤ K / r
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk₂ : k₁ ≤ k₂`
- `hr₁ : L.core < r₁`
