# The partial waves as functions of the energy

Module `PhyslibColdAtoms.Scattering.EnergyRange`, source [`PhyslibColdAtoms/Scattering/EnergyRange.lean`](../../../PhyslibColdAtoms/Scattering/EnergyRange.lean).

## Overview

The regular partial waves and their limits far away depend continuously on the wave number `k`, and so
does the amplitude of each partial wave.

## Key results

* `LongTail.continuous_radial_energy` : the wave and its slope at a fixed distance.
* `LongTail.exists_far_bound` : the factors reach their limits at the rate `1/r`, for a range of `k`.
* `LongTail.continuousOn_partialAmplitude` : **`f_l(k)` is continuous** for `k > 0`.

## Hypotheses

The potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on.

## A. Each partial wave depends continuously on the wave number

### `PhyslibColdAtoms.Scattering.LongTail.continuous_regular_flux`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_regular_flux
  {L : PhyslibColdAtoms.Scattering.LongTail} (d : ℕ) {r : ℝ} (hr : L.core ≤ r) :
  (Continuous fun k => L.regular d k r) ∧ Continuous fun k => L.flux d k r
```

Hypotheses:

- `hr : L.core ≤ r`

### `PhyslibColdAtoms.Scattering.LongTail.continuous_radial_energy`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_radial_energy
  {L : PhyslibColdAtoms.Scattering.LongTail} (l : ℕ) {r : ℝ} (hr : L.core ≤ r) :
  (Continuous fun k => L.radial l k r) ∧ Continuous fun k => L.radialSlope l k r
```

Hypotheses:

- `hr : L.core ≤ r`

### `PhyslibColdAtoms.Scattering.LongTail.exists_radial_bound`

One bound for a partial wave up to a given distance, for a range of wave numbers.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_radial_bound {L : PhyslibColdAtoms.Scattering.LongTail}
  (l : ℕ) (K : ℝ) {b : ℝ} (hb : L.core ≤ b) :
  ∃ B, 0 ≤ B ∧ ∀ (k : ℝ), |k| ≤ K → ∀ r ∈ Set.Icc L.core b, |L.radial l k r| ≤ B
```

Hypotheses:

- `hb : L.core ≤ b`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_factors_energy`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_factors_energy
  {L : PhyslibColdAtoms.Scattering.LongTail} (l : ℕ) {r : ℝ} (hr : L.core < r) :
  ContinuousOn (fun k => L.sineFactor l k r) (Set.Ioi 0) ∧
    ContinuousOn (fun k => L.cosineFactor l k r) (Set.Ioi 0)
```

Hypotheses:

- `hr : L.core < r`

## B. The amplitudes depend continuously on the wave number

### `PhyslibColdAtoms.Scattering.LongTail.exists_far_bound`

The factors approach their limits at the same rate for a range of wave numbers.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_far_bound {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁)
  (l : ℕ) (hk₂ : k₁ ≤ k₂) :
  ∃ a₀ K,
    R ≤ a₀ ∧
      1 ≤ a₀ ∧
        0 ≤ K ∧
          ∀ k ∈ Set.Icc k₁ k₂,
            ∀ (a : ℝ),
              a₀ ≤ a →
                |L.farSin l k - L.sineFactor l k a| + |L.farCos l k - L.cosineFactor l k a| ≤
                    K / a ∧
                  |L.sineFactor l k a| + |L.cosineFactor l k a| ≤ K ∧
                    ∀ (x : ℝ),
                      k₁ * a₀ ≤ x →
                        |PhyslibColdAtoms.Scattering.freeS l x| ≤ 2 ∧
                          |PhyslibColdAtoms.Scattering.freeC l x| ≤ 2
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk₂ : k₁ ≤ k₂`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_far`

The limits of the two factors are continuous functions of the wave number.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_far {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (l : ℕ) :
  ContinuousOn (L.farSin l) (Set.Ioi 0) ∧ ContinuousOn (L.farCos l) (Set.Ioi 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_farFactor`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_farFactor
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (l : ℕ) : ContinuousOn (L.farFactor l) (Set.Ioi 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_partialAmplitude`

**The amplitude of each partial wave is a continuous function of the energy.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_partialAmplitude
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (l : ℕ) :
  ContinuousOn (L.partialAmplitude l) (Set.Ioi 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`

### `PhyslibColdAtoms.Scattering.LongTail.continuousOn_scatteredPart_energy`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuousOn_scatteredPart_energy
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (l : ℕ) {r : ℝ} (hr : L.core < r) :
  ContinuousOn (fun k => L.scatteredPart l k r) (Set.Ioi 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hr : L.core < r`
