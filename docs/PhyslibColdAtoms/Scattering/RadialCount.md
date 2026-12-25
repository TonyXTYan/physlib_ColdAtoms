# One partial wave of a packet keeps its atoms at all times

Module `PhyslibColdAtoms.Scattering.RadialCount`, source [`PhyslibColdAtoms/Scattering/RadialCount.lean`](../../../PhyslibColdAtoms/Scattering/RadialCount.lean).

## Overview

One partial wave of a packet is `w(r, t) = ∫ A(K) e^{-ic|K|²t} u_l(|K|, r) d³K`. The atoms in it up to the
distance `ρ` can only change by what flows through the sphere there, because `u_l = 0` at the core. For a
pair of energies this flow is `u_k u'_{k'} - u'_k u_{k'}`, divided by `k² - k'²`. Far away the waves oscillate in
`ρ` with a rate that depends on the energy, and over a range of energies the flow averages out. So the
atoms in one partial wave are the same at any two times.

## Key results

* `tendsto_integral_distance` : the Riemann-Lebesgue lemma for the distance.
* `LongTail.tendsto_integral_radial` : a partial wave and its slope, averaged over the energies, go to zero
  far away, with the whole `1/r⁶` tail.
* `LongTail.integral_radial_mul` : `(k² - k'²) ∫ u_k u_{k'} dr` up to `ρ` is the flow through the sphere.
* `LongTail.tendsto_waveAt_sub` : the count up to `ρ` at two times differs by an amount that tends to zero.
* `LongTail.lintegral_waveAt` : **one partial wave holds the same number of atoms at all times**.

## Hypotheses

The potential is bounded outside the core and `|U| ≤ D/r⁶` from some distance on. The amplitudes `A` are
integrable, with momenta in a bounded range away from zero.

## A. Oscillations far away average out

### `PhyslibColdAtoms.Scattering.tendsto_integral_distance`

**The Riemann-Lebesgue lemma for the distance.**

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_integral_distance {F : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hF : MeasureTheory.Integrable F MeasureTheory.volume) :
  Filter.Tendsto
    (fun r =>
      ∫ (K : PhyslibColdAtoms.Scattering.Space3), Complex.exp (Complex.I * ↑(‖K‖ * r)) * F K)
    (Filter.cocompact ℝ) (nhds 0)
```

Hypotheses:

- `hF : MeasureTheory.Integrable F MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.tendsto_integral_sin_cos`

The same for sines and cosines with any phase.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_integral_sin_cos {F : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hF : MeasureTheory.Integrable F MeasureTheory.volume) (b : ℝ) :
  Filter.Tendsto
      (fun r => ∫ (K : PhyslibColdAtoms.Scattering.Space3), ↑(Real.sin (‖K‖ * r - b)) * F K)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun r => ∫ (K : PhyslibColdAtoms.Scattering.Space3), ↑(Real.cos (‖K‖ * r - b)) * F K)
      Filter.atTop (nhds 0)
```

Hypotheses:

- `hF : MeasureTheory.Integrable F MeasureTheory.volume`

## B. The partial waves far away, for a range of energies

### `PhyslibColdAtoms.Scattering.LongTail.continuous_radial_vector`

Partial waves are measurable in the wave vector.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_radial_vector
  {L : PhyslibColdAtoms.Scattering.LongTail} (l : ℕ) {r : ℝ} (hr : L.core ≤ r) :
  (Continuous fun K => ↑(L.radial l ‖K‖ r)) ∧ Continuous fun K => ↑(L.radialSlope l ‖K‖ r)
```

Hypotheses:

- `hr : L.core ≤ r`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_radial_osc`

The form of a partial wave and of its slope far away.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_radial_osc {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {k : ℝ} (hk : 0 < k)
  (l : ℕ) :
  Filter.Tendsto
      (fun r =>
        L.radial l k r -
          (L.farSin l k * Real.sin (k * r - ↑l * (Real.pi / 2)) +
            L.farCos l k * Real.cos (k * r - ↑l * (Real.pi / 2))))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun r =>
        L.radialSlope l k r -
          (k * L.farSin l k * Real.cos (k * r - ↑l * (Real.pi / 2)) +
            -(k * L.farCos l k) * Real.sin (k * r - ↑l * (Real.pi / 2))))
      Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.LongTail.exists_radial_far_bound`

One bound for a partial wave and its slope far away.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_radial_far_bound
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁) (hk₂ : k₁ ≤ k₂) (l : ℕ) :
  ∃ a M,
    L.core < a ∧
      0 ≤ M ∧
        ∀ k ∈ Set.Icc k₁ k₂, ∀ (r : ℝ), a ≤ r → |L.radial l k r| ≤ M ∧ |L.radialSlope l k r| ≤ M
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk₂ : k₁ ≤ k₂`

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_integral_radial`

**A partial wave far away averages out over the energies**, and so does its slope.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_integral_radial
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R k₁ k₂ : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁) (hk₂ : k₁ ≤ k₂) (l : ℕ)
  {F : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hF : MeasureTheory.Integrable F MeasureTheory.volume)
  (h0 : ∀ K ∉ PhyslibColdAtoms.Scattering.shell k₁ k₂, F K = 0) :
  Filter.Tendsto (fun r => ∫ (K : PhyslibColdAtoms.Scattering.Space3), ↑(L.radial l ‖K‖ r) * F K)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun r => ∫ (K : PhyslibColdAtoms.Scattering.Space3), ↑(L.radialSlope l ‖K‖ r) * F K)
      Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk₂ : k₁ ≤ k₂`
- `hF : MeasureTheory.Integrable F MeasureTheory.volume`
- `h0 : ∀ K ∉ PhyslibColdAtoms.Scattering.shell k₁ k₂, F K = 0`

## C. The flow through a sphere

### `PhyslibColdAtoms.Scattering.LongTail.continuous_radial_place`

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.continuous_radial_place
  {L : PhyslibColdAtoms.Scattering.LongTail} (l : ℕ) (k : ℝ) : Continuous (L.radial l k)
```

### `PhyslibColdAtoms.Scattering.LongTail.integral_radial_mul`

**What two energies have in common up to the distance `ρ` flows through the sphere there**: nothing
flows through the core.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.integral_radial_mul {L : PhyslibColdAtoms.Scattering.LongTail}
  (l : ℕ) (k k' : ℝ) {ρ : ℝ} (hρ : L.core < ρ) :
  (k ^ 2 - k' ^ 2) * ∫ (r : ℝ) in L.core..ρ, L.radial l k r * L.radial l k' r =
    L.radial l k ρ * L.radialSlope l k' ρ - L.radialSlope l k ρ * L.radial l k' ρ
```

Hypotheses:

- `hρ : L.core < ρ`

## D. One partial wave of a packet

### `PhyslibColdAtoms.Scattering.LongTail.waveAt`

One partial wave of a packet at the distance `r`, times `r`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.waveAt (L : PhyslibColdAtoms.Scattering.LongTail) (l : ℕ)
  (A : PhyslibColdAtoms.Scattering.Space3 → ℂ) (c t r : ℝ) : ℂ
```

Definition:

```lean
noncomputable def waveAt (l : ℕ) (A : Space3 → ℂ) (c t r : ℝ) : ℂ :=
  ∫ K, energyPhase c t ‖K‖ * (A K * L.radial l ‖K‖ r)
```

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_waveAt_sub`

**The atoms in one partial wave up to a far distance** change by an amount that tends to zero.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_waveAt_sub {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁)
  (hk₂ : k₁ ≤ k₂) (l : ℕ) {A : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hA : MeasureTheory.Integrable A MeasureTheory.volume)
  (h0 : ∀ K ∉ PhyslibColdAtoms.Scattering.shell k₁ k₂, A K = 0) (c t s : ℝ) :
  Filter.Tendsto
    (fun ρ =>
      (∫ (r : ℝ) in L.core..ρ, ‖L.waveAt l A c t r‖ ^ 2) -
        ∫ (r : ℝ) in L.core..ρ, ‖L.waveAt l A c s r‖ ^ 2)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk₂ : k₁ ≤ k₂`
- `hA : MeasureTheory.Integrable A MeasureTheory.volume`
- `h0 : ∀ K ∉ PhyslibColdAtoms.Scattering.shell k₁ k₂, A K = 0`

### `PhyslibColdAtoms.Scattering.LongTail.waveAt_facts`

A partial wave is measurable in the distance, and bounded up to every distance.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.waveAt_facts {L : PhyslibColdAtoms.Scattering.LongTail}
  {k₁ k₂ : ℝ} (l : ℕ) {A : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hA : MeasureTheory.Integrable A MeasureTheory.volume)
  (h0 : ∀ K ∉ PhyslibColdAtoms.Scattering.shell k₁ k₂, A K = 0) (c t : ℝ) :
  MeasureTheory.AEStronglyMeasurable (L.waveAt l A c t)
      (MeasureTheory.volume.restrict (Set.Ioi L.core)) ∧
    ∀ (ρ : ℝ), L.core < ρ → ∃ C, ∀ r ∈ Set.Ioc L.core ρ, ‖L.waveAt l A c t r‖ ≤ C
```

Hypotheses:

- `hA : MeasureTheory.Integrable A MeasureTheory.volume`
- `h0 : ∀ K ∉ PhyslibColdAtoms.Scattering.shell k₁ k₂, A K = 0`

### `PhyslibColdAtoms.Scattering.LongTail.lintegral_waveAt`

**One partial wave of a packet holds the same number of atoms at all times.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.lintegral_waveAt {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R k₁ k₂ : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (hk₁ : 0 < k₁)
  (hk₂ : k₁ ≤ k₂) (l : ℕ) {A : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hA : MeasureTheory.Integrable A MeasureTheory.volume)
  (h0 : ∀ K ∉ PhyslibColdAtoms.Scattering.shell k₁ k₂, A K = 0) (c t s : ℝ) :
  ∫⁻ (r : ℝ) in Set.Ioi L.core, ‖L.waveAt l A c t r‖ₑ ^ 2 =
    ∫⁻ (r : ℝ) in Set.Ioi L.core, ‖L.waveAt l A c s r‖ₑ ^ 2
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hk₁ : 0 < k₁`
- `hk₂ : k₁ ≤ k₂`
- `hA : MeasureTheory.Integrable A MeasureTheory.volume`
- `h0 : ∀ K ∉ PhyslibColdAtoms.Scattering.shell k₁ k₂, A K = 0`
