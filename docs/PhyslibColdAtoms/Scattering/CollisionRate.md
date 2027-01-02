# The collision rate of two distinguishable atoms

Module `PhyslibColdAtoms.Scattering.CollisionRate`, source [`PhyslibColdAtoms/Scattering/CollisionRate.lean`](../../../PhyslibColdAtoms/Scattering/CollisionRate.lean).

## Overview

Start with the leading transition probability to a final plane wave. Integrate over
the outgoing relative wave vector at fixed total momentum, with one internal channel.
Dividing by the observation time gives a rate. The density of states and Fermi's
golden rule evaluate its limit. For a contact interaction of strength g = 2πħ²a/μ,
the factor (g/Ω)² combines with the density to give 4πa² times the incident flux v/Ω.

## Key results

* `rate_eq_firstRate` changes variables from wave vector to energy.
* `tendsto_contact_rate` only needs the contact strength at the incident energy.
* `tendsto_pairRate` gives 4πa²v/Ω and `tendsto_rate_per_flux` recovers 4πa².
* `pairRate_error_le` bounds the error uniformly in the incident wave number.
* `flux_error_le` and `tendsto_rate_per_flux_of_energy_time` allow the incident
  energy to decrease as the observation time grows.
* `tendsto_crossSection_sub_rate` compares the result with every partial wave.
  `hardSphere_comparison` verifies the extra scattering hypotheses for a hard sphere.
* `tendsto_targetRate` gives nσv for additive rates at a common relative speed.

## Hypotheses

The masses and the volume are positive. Count distinguishable particles with empty
outgoing modes. Use Ω d³k/(2π)³ for the continuum of final states and keep only the
leading perturbative probability. There is no long-time limit of the exact finite-box
dynamics here. The scattering length enters through the low-energy contact model.

## From the outgoing wave vector to energy

### `PhyslibColdAtoms.Scattering.RelativeStates.modeProbability`

Leading probability to one mode of outgoing wave number k.

```lean
def PhyslibColdAtoms.Scattering.RelativeStates.modeProbability (μ E₀ : ℝ) (M : ℝ → ℂ) (t k : ℝ) : ℝ
```

Definition:

```lean
def modeProbability (μ E₀ : ℝ) (M : ℝ → ℂ) (t k : ℝ) : ℝ :=
  firstProbability ℏ t (kinetic μ k - E₀) (‖M (kinetic μ k)‖ ^ 2)
```

### `PhyslibColdAtoms.Scattering.RelativeStates.rate`

Integrate the leading transition probability over outgoing wave vectors,
then divide by time. The matrix element M may depend on the outgoing energy.

```lean
def PhyslibColdAtoms.Scattering.RelativeStates.rate (μ Ω E₀ : ℝ) (M : ℝ → ℂ) (t : ℝ) : ℝ
```

Definition:

```lean
def rate (μ Ω E₀ : ℝ) (M : ℝ → ℂ) (t : ℝ) : ℝ :=
  Ω / (2 * π) ^ 3 * (∫ K : Space3, modeProbability μ E₀ M t ‖K‖) / t
```

### `PhyslibColdAtoms.Scattering.RelativeStates.rate_eq_firstRate`

The three-dimensional integral has the spectral weight ρ(E) |M(E)|².

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.rate_eq_firstRate {μ : ℝ} (hμ : 0 < μ) (Ω E₀ : ℝ)
  (M : ℝ → ℂ) :
  PhyslibColdAtoms.Scattering.RelativeStates.rate μ Ω E₀ M =
    PhyslibQuantumMechanics.Dynamics.Transitions.firstRate (↑Constants.ℏ) E₀ fun E =>
      PhyslibColdAtoms.Scattering.RelativeStates.density μ Ω E * ‖M E‖ ^ 2
```

Hypotheses:

- `hμ : 0 < μ`

### `PhyslibColdAtoms.Scattering.RelativeStates.integrable_weight`

A bounded matrix element suffices even though the density itself is unbounded.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.integrable_weight {μ C : ℝ} {M : ℝ → ℂ} (hμ : 0 < μ)
  (Ω : ℝ) (hm : Measurable M) (hb : ∀ (E : ℝ), ‖M E‖ ≤ C) :
  MeasureTheory.Integrable
    (fun E => PhyslibColdAtoms.Scattering.RelativeStates.density μ Ω E * ‖M E‖ ^ 2 / (1 + E ^ 2))
    MeasureTheory.volume
```

Hypotheses:

- `hμ : 0 < μ`
- `hm : Measurable M`
- `hb : ∀ (E : ℝ), ‖M E‖ ≤ C`

### `PhyslibColdAtoms.Scattering.RelativeStates.integrable_probability`

The outgoing wave vector integral is absolutely convergent at every finite time.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.integrable_probability {μ Ω C : ℝ} {M : ℝ → ℂ}
  (hμ : 0 < μ) (hΩ : 0 < Ω) (E₀ t : ℝ) (hm : Measurable M) (hb : ∀ (E : ℝ), ‖M E‖ ≤ C) :
  MeasureTheory.Integrable
    (fun K => PhyslibColdAtoms.Scattering.RelativeStates.modeProbability μ E₀ M t ‖K‖)
    MeasureTheory.volume
```

Hypotheses:

- `hμ : 0 < μ`
- `hΩ : 0 < Ω`
- `hm : Measurable M`
- `hb : ∀ (E : ℝ), ‖M E‖ ≤ C`

### `PhyslibColdAtoms.Scattering.RelativeStates.tendsto_rate`

**Golden rule in three dimensions.** Only the matrix element at the incident
energy enters the limit. Continuity is needed there alone.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.tendsto_rate {μ C : ℝ} {M : ℝ → ℂ} (hμ : 0 < μ)
  (Ω E₀ : ℝ) (hm : Measurable M) (hb : ∀ (E : ℝ), ‖M E‖ ≤ C) (hc : ContinuousAt M E₀) :
  Filter.Tendsto (PhyslibColdAtoms.Scattering.RelativeStates.rate μ Ω E₀ M) Filter.atTop
    (nhds
      (2 * Real.pi / ↑Constants.ℏ *
        (PhyslibColdAtoms.Scattering.RelativeStates.density μ Ω E₀ * ‖M E₀‖ ^ 2)))
```

Hypotheses:

- `hμ : 0 < μ`
- `hm : Measurable M`
- `hb : ∀ (E : ℝ), ‖M E‖ ≤ C`
- `hc : ContinuousAt M E₀`

## The contact interaction

### `PhyslibColdAtoms.Scattering.RelativeStates.speed`

Relative speed for wave number k.

```lean
def PhyslibColdAtoms.Scattering.RelativeStates.speed (μ k : ℝ) : ℝ
```

Definition:

```lean
def speed (μ k : ℝ) : ℝ := ℏ * k / μ
```

### `PhyslibColdAtoms.Scattering.RelativeStates.pairRate`

The leading rate for a pair, using the constant matrix element g/Ω.

```lean
def PhyslibColdAtoms.Scattering.RelativeStates.pairRate (m₁ m₂ a Ω k : ℝ) : ℝ → ℝ
```

Definition:

```lean
def pairRate (m₁ m₂ a Ω k : ℝ) : ℝ → ℝ :=
  rate (reducedMass m₁ m₂) Ω (kinetic (reducedMass m₁ m₂) k)
    (fun _ => (speciesCoupling m₁ m₂ a / Ω : ℝ))
```

### `PhyslibColdAtoms.Scattering.RelativeStates.tendsto_contact_rate`

**One pair, one channel.** The on-shell value |M|² = (g/Ω)² suffices.
The matrix element away from that energy need only be bounded and measurable.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.tendsto_contact_rate {Ω k m₁ m₂ C : ℝ} {M : ℝ → ℂ}
  (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω) (hk : 0 ≤ k) (hm : Measurable M)
  (hb : ∀ (E : ℝ), ‖M E‖ ≤ C)
  (hc :
    ContinuousAt M
      (PhyslibColdAtoms.Bogoliubov.kinetic (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k))
  (hs :
    ‖M (PhyslibColdAtoms.Bogoliubov.kinetic (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k)‖ ^
        2 =
      (PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a / Ω) ^ 2) :
  Filter.Tendsto
    (PhyslibColdAtoms.Scattering.RelativeStates.rate (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
      Ω (PhyslibColdAtoms.Bogoliubov.kinetic (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k) M)
    Filter.atTop
    (nhds
      (4 * Real.pi * a ^ 2 *
          PhyslibColdAtoms.Scattering.RelativeStates.speed
            (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k /
        Ω))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hΩ : 0 < Ω`
- `hk : 0 ≤ k`
- `hm : Measurable M`
- `hb : ∀ (E : ℝ), ‖M E‖ ≤ C`
- `hc : ContinuousAt M (PhyslibColdAtoms.Bogoliubov.kinetic (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k)`
- `hs : ‖M (PhyslibColdAtoms.Bogoliubov.kinetic (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k)‖ ^ 2 = (PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a / Ω) ^ 2`

### `PhyslibColdAtoms.Scattering.RelativeStates.tendsto_pairRate`

**The per-pair rate is 4πa²v/Ω.** This includes the zero limit at threshold.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.tendsto_pairRate {Ω k m₁ m₂ : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω) (hk : 0 ≤ k) :
  Filter.Tendsto (PhyslibColdAtoms.Scattering.RelativeStates.pairRate m₁ m₂ a Ω k) Filter.atTop
    (nhds
      (4 * Real.pi * a ^ 2 *
          PhyslibColdAtoms.Scattering.RelativeStates.speed
            (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k /
        Ω))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hΩ : 0 < Ω`
- `hk : 0 ≤ k`

### `PhyslibColdAtoms.Scattering.RelativeStates.pairRate_error_le`

**Finite observation time.** The same bound works at every incoming wave
number k, including zero. The coefficient of √E in the spectral weight is D.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.pairRate_error_le {Ω k m₁ m₂ : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω) (hk : 0 ≤ k) {t : ℝ} (ht : 0 < t) :
  have D :=
    PhyslibColdAtoms.Scattering.RelativeStates.density
        (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) Ω 1 *
      (PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a / Ω) ^ 2;
  |PhyslibColdAtoms.Scattering.RelativeStates.pairRate m₁ m₂ a Ω k t -
        4 * Real.pi * a ^ 2 *
            PhyslibColdAtoms.Scattering.RelativeStates.speed
              (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k /
          Ω| ≤
    12 * D / ↑Constants.ℏ * √(2 * ↑Constants.ℏ / t)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hΩ : 0 < Ω`
- `hk : 0 ≤ k`
- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.RelativeStates.tendsto_rate_per_flux`

**Rate divided by incident flux** for a non-stationary pair.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.tendsto_rate_per_flux {Ω k m₁ m₂ : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω) (hk : 0 < k) :
  Filter.Tendsto
    (fun t =>
      PhyslibColdAtoms.Scattering.RelativeStates.pairRate m₁ m₂ a Ω k t /
        (PhyslibColdAtoms.Scattering.RelativeStates.speed
            (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k /
          Ω))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hΩ : 0 < Ω`
- `hk : 0 < k`

### `PhyslibColdAtoms.Scattering.RelativeStates.flux_error_le`

**Resolving a nonzero energy.** The absolute error in the cross section
inferred from the rate is bounded by 24a²√(2ħ/(Et)). Dividing by the flux
requires a strictly positive wave number.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.flux_error_le {Ω k m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (a : ℝ) (hΩ : 0 < Ω) (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
  |PhyslibColdAtoms.Scattering.RelativeStates.pairRate m₁ m₂ a Ω k t /
          (PhyslibColdAtoms.Scattering.RelativeStates.speed
              (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k /
            Ω) -
        4 * Real.pi * a ^ 2| ≤
    24 * a ^ 2 *
      √(2 * ↑Constants.ℏ /
          (PhyslibColdAtoms.Bogoliubov.kinetic (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k *
            t))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hΩ : 0 < Ω`
- `hk : 0 < k`
- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.RelativeStates.tendsto_rate_per_flux_of_energy_time`

**A joint limit.** Even if the beam slows down as t grows, the cross section
tends to 4πa² provided E(t)t grows without bound.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.tendsto_rate_per_flux_of_energy_time {Ω m₁ m₂ : ℝ}
  (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω) {k : ℝ → ℝ}
  (hk : ∀ᶠ (t : ℝ) in Filter.atTop, 0 < k t)
  (hEt :
    Filter.Tendsto
      (fun t =>
        PhyslibColdAtoms.Bogoliubov.kinetic (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) (k t) *
          t)
      Filter.atTop Filter.atTop) :
  Filter.Tendsto
    (fun t =>
      PhyslibColdAtoms.Scattering.RelativeStates.pairRate m₁ m₂ a Ω (k t) t /
        (PhyslibColdAtoms.Scattering.RelativeStates.speed
            (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) (k t) /
          Ω))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hΩ : 0 < Ω`
- `hk : ∀ᶠ (t : ℝ) in Filter.atTop, 0 < k t`
- `hEt : Filter.Tendsto (fun t => PhyslibColdAtoms.Bogoliubov.kinetic (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) (k t) * t) Filter.atTop Filter.atTop`

### `PhyslibColdAtoms.Scattering.RelativeStates.tendsto_cutoff`

A sharp upper energy cut-off above the incident energy gives the same limit.
This permits a finite bandwidth for the effective contact interaction.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.tendsto_cutoff {Ω k m₁ m₂ : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω) (hk : 0 ≤ k) {Λ : ℝ}
  (hΛ : PhyslibColdAtoms.Bogoliubov.kinetic (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k < Λ) :
  Filter.Tendsto
    (PhyslibColdAtoms.Scattering.RelativeStates.rate (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
      Ω (PhyslibColdAtoms.Bogoliubov.kinetic (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k)
      ((Set.Iio Λ).indicator fun x => ↑(PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a / Ω)))
    Filter.atTop
    (nhds
      (4 * Real.pi * a ^ 2 *
          PhyslibColdAtoms.Scattering.RelativeStates.speed
            (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k /
        Ω))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hΩ : 0 < Ω`
- `hk : 0 ≤ k`
- `hΛ : PhyslibColdAtoms.Bogoliubov.kinetic (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k < Λ`

## Comparison with scattering waves

### `PhyslibColdAtoms.Scattering.RelativeStates.tendsto_crossSection_sub_rate`

**Agreement at low energy.** The cross section from every partial wave
approaches the rate per flux from the contact model. First take the long-time
limit of the leading transition rate at each positive k, then send k to zero.
The hypotheses on the higher waves and resonances are those of the scattering theorem.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.tendsto_crossSection_sub_rate {Ω m₁ m₂ : ℝ}
  {S : PhyslibColdAtoms.Scattering.ShortRange} {e : PhyslibColdAtoms.Scattering.Space3}
  (hR : 0 < S.range) (he : ‖e‖ = 1)
  (hg : ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (l : ℕ), 1 < l → S.GrowsAtEdge l k)
  (hp : S.p 0 S.range ≠ 0) (hA : S.pFar ≠ 0) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hΩ : 0 < Ω) :
  Filter.Tendsto
    (fun k =>
      PhyslibColdAtoms.Scattering.totalCrossSection (S.fullAmplitude k e) -
        Filter.atTop.limUnder fun t =>
          PhyslibColdAtoms.Scattering.RelativeStates.pairRate m₁ m₂ S.scatteringLength Ω k t /
            (PhyslibColdAtoms.Scattering.RelativeStates.speed
                (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k /
              Ω))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

Hypotheses:

- `hR : 0 < S.range`
- `he : ‖e‖ = 1`
- `hg : ∀ᶠ (k : ℝ) in nhdsWithin 0 (Set.Ioi 0), ∀ (l : ℕ), 1 < l → S.GrowsAtEdge l k`
- `hp : S.p 0 S.range ≠ 0`
- `hA : S.pFar ≠ 0`
- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hΩ : 0 < Ω`

### `PhyslibColdAtoms.Scattering.RelativeStates.hardSphere_comparison`

A hard sphere satisfies the comparison hypotheses at every positive radius.
Use its radius for the scattering length in the contact model.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.hardSphere_comparison {Ω m₁ m₂ R : ℝ} (hR : 0 < R)
  {e : PhyslibColdAtoms.Scattering.Space3} (he : ‖e‖ = 1) (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hΩ : 0 < Ω) :
  Filter.Tendsto
    (fun k =>
      PhyslibColdAtoms.Scattering.totalCrossSection
          ((PhyslibColdAtoms.Scattering.hardSphere R ⋯).fullAmplitude k e) -
        Filter.atTop.limUnder fun t =>
          PhyslibColdAtoms.Scattering.RelativeStates.pairRate m₁ m₂ R Ω k t /
            (PhyslibColdAtoms.Scattering.RelativeStates.speed
                (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) k /
              Ω))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
```

Hypotheses:

- `hR : 0 < R`
- `he : ‖e‖ = 1`
- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hΩ : 0 < Ω`

## A dilute gas of targets

### `PhyslibColdAtoms.Scattering.RelativeStates.incoming`

Wave number from the relative velocity of two atoms, ħk = μ |v₁ − v₂|.

```lean
def PhyslibColdAtoms.Scattering.RelativeStates.incoming (μ : ℝ)
  (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
def incoming (μ : ℝ) (v₁ v₂ : Space3) : ℝ := μ * ‖v₁ - v₂‖ / ℏ
```

### `PhyslibColdAtoms.Scattering.RelativeStates.kinetic_incoming`

Relative kinetic energy for the incoming velocities.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.kinetic_incoming {μ : ℝ} (hμ : 0 < μ)
  (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Bogoliubov.kinetic μ
      (PhyslibColdAtoms.Scattering.RelativeStates.incoming μ v₁ v₂) =
    μ / 2 * ‖v₁ - v₂‖ ^ 2
```

Hypotheses:

- `hμ : 0 < μ`

### `PhyslibColdAtoms.Scattering.RelativeStates.tendsto_sum_rates`

**A sum over targets with different velocities.** The input is that
distinct collision channels contribute additively, with no final-state occupation.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.tendsto_sum_rates {Ω m₁ m₂ : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω) {N : ℕ} (v : PhyslibColdAtoms.Scattering.Space3)
  (w : Fin N → PhyslibColdAtoms.Scattering.Space3) :
  Filter.Tendsto
    (fun t =>
      ∑ i,
        PhyslibColdAtoms.Scattering.RelativeStates.pairRate m₁ m₂ a Ω
          (PhyslibColdAtoms.Scattering.RelativeStates.incoming
            (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) v (w i))
          t)
    Filter.atTop (nhds (4 * Real.pi * a ^ 2 / Ω * ∑ i, ‖v - w i‖))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hΩ : 0 < Ω`

### `PhyslibColdAtoms.Scattering.RelativeStates.tendsto_targetRate`

**The dilute-gas rate nσv.** Add the leading rates for N targets
in volume Ω, each at the same relative speed v.

```lean
theorem PhyslibColdAtoms.Scattering.RelativeStates.tendsto_targetRate {Ω m₁ m₂ : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hΩ : 0 < Ω) {N : ℕ} (v : PhyslibColdAtoms.Scattering.Space3)
  (w : Fin N → PhyslibColdAtoms.Scattering.Space3) {s : ℝ} (hs : ∀ (i : Fin N), ‖v - w i‖ = s) :
  Filter.Tendsto
    (fun t =>
      ∑ i,
        PhyslibColdAtoms.Scattering.RelativeStates.pairRate m₁ m₂ a Ω
          (PhyslibColdAtoms.Scattering.RelativeStates.incoming
            (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) v (w i))
          t)
    Filter.atTop (nhds (↑N / Ω * (4 * Real.pi * a ^ 2) * s))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hΩ : 0 < Ω`
- `hs : ∀ (i : Fin N), ‖v - w i‖ = s`
