# Hanbury Brown and Twiss correlations with finite detector bins

Module `PhyslibColdAtoms.Correlations.DetectorBins`, source [`PhyslibColdAtoms/Correlations/DetectorBins.lean`](../../../PhyslibColdAtoms/Correlations/DetectorBins.lean).

## Overview

Each detector samples finitely many positions. Its response at a point can include
a quadrature weight and an efficiency. Sum the coincidence counts over both bins
and divide by the product of the summed singles. A bright part of a bin then carries
more weight than a faint part, even if the efficiencies are equal.

## Key results

* `measured_eq_average` gives the weight of each pair of positions in the measured
  correlation. `sum_share` and `share_nonneg` show that the weights form a probability
  distribution in each bin.
* `measured_scale` shows that a uniform efficiency change in either arm cancels.
* `tendsto_bins_bose` and `tendsto_bins_fermi` take the limit of the summed thermal
  counts of the released gas. Each local value is one plus or minus the coherence.
* `point_response` recovers a pair of point detectors.

## Hypotheses

The two detector responses multiply. We count ordered pairs of distinct atoms,
using normal ordering also when the bins overlap. There is no added background,
dead time or saturation. A physical normalisation needs positive total singles in
both bins. The released gas is ideal, in thermal equilibrium in a harmonic trap
with positive temperature and fugacity between zero and one. Both atoms are
observed at the same time. The number of sample positions stays finite while
the field includes more and more trap levels.

## Counts and weights

### `PhyslibColdAtoms.Correlations.DetectorBins.Active`

A nonnegative detector response with at least one active point.

```lean
def PhyslibColdAtoms.Correlations.DetectorBins.Active.{u_1} {ι : Type u_1} (a : ι → ℝ) : Prop
```

Definition:

```lean
def Active (a : ι → ℝ) : Prop := (∀ i, 0 ≤ a i) ∧ ∃ i, 0 < a i
```

### `PhyslibColdAtoms.Correlations.DetectorBins.singles`

Mean count in a bin with response `a` and local density `ρ`.

```lean
def PhyslibColdAtoms.Correlations.DetectorBins.singles.{u_1} {ι : Type u_1} [Fintype ι] (a ρ : ι → ℝ) :
  ℝ
```

Definition:

```lean
def singles (a ρ : ι → ℝ) : ℝ := ∑ i, a i * ρ i
```

### `PhyslibColdAtoms.Correlations.DetectorBins.pairs`

Mean coincidence count for two independent detector responses.

```lean
def PhyslibColdAtoms.Correlations.DetectorBins.pairs.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) (C : ι → κ → ℝ) : ℝ
```

Definition:

```lean
def pairs (a : ι → ℝ) (b : κ → ℝ) (C : ι → κ → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * b j * C i j
```

### `PhyslibColdAtoms.Correlations.DetectorBins.measured`

Measured second-order correlation. The denominator is the count expected
for independent atoms.

```lean
def PhyslibColdAtoms.Correlations.DetectorBins.measured.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) (ρ : ι → ℝ) (σ : κ → ℝ) (C : ι → κ → ℝ) : ℝ
```

Definition:

```lean
def measured (a : ι → ℝ) (b : κ → ℝ) (ρ : ι → ℝ) (σ : κ → ℝ) (C : ι → κ → ℝ) : ℝ :=
  pairs a b C / (singles a ρ * singles b σ)
```

### `PhyslibColdAtoms.Correlations.DetectorBins.share`

Fraction of the singles in the bin coming from sample point `i`.

```lean
def PhyslibColdAtoms.Correlations.DetectorBins.share.{u_1} {ι : Type u_1} [Fintype ι] (a ρ : ι → ℝ)
  (i : ι) : ℝ
```

Definition:

```lean
def share (a ρ : ι → ℝ) (i : ι) : ℝ := a i * ρ i / singles a ρ
```

### `PhyslibColdAtoms.Correlations.DetectorBins.average`

Average of the local correlations, with one singles weight for each arm.

```lean
def PhyslibColdAtoms.Correlations.DetectorBins.average.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) (ρ : ι → ℝ) (σ : κ → ℝ) (g : ι → κ → ℝ) : ℝ
```

Definition:

```lean
def average (a : ι → ℝ) (b : κ → ℝ) (ρ : ι → ℝ) (σ : κ → ℝ) (g : ι → κ → ℝ) : ℝ :=
  ∑ i, ∑ j, share a ρ i * share b σ j * g i j
```

### `PhyslibColdAtoms.Correlations.DetectorBins.singles_pos`

An active bin has positive singles when the density is positive throughout.

```lean
theorem PhyslibColdAtoms.Correlations.DetectorBins.singles_pos.{u_1} {ι : Type u_1} [Fintype ι]
  {a ρ : ι → ℝ} (ha : PhyslibColdAtoms.Correlations.DetectorBins.Active a)
  (hρ : ∀ (i : ι), 0 < ρ i) : 0 < PhyslibColdAtoms.Correlations.DetectorBins.singles a ρ
```

Hypotheses:

- `ha : PhyslibColdAtoms.Correlations.DetectorBins.Active a`
- `hρ : ∀ (i : ι), 0 < ρ i`

### `PhyslibColdAtoms.Correlations.DetectorBins.share_nonneg`

Nonnegative density and response give each sample a nonnegative weight.

```lean
theorem PhyslibColdAtoms.Correlations.DetectorBins.share_nonneg.{u_1} {ι : Type u_1} [Fintype ι]
  {a ρ : ι → ℝ} (ha : ∀ (i : ι), 0 ≤ a i) (hρ : ∀ (i : ι), 0 ≤ ρ i) (i : ι) :
  0 ≤ PhyslibColdAtoms.Correlations.DetectorBins.share a ρ i
```

Hypotheses:

- `ha : ∀ (i : ι), 0 ≤ a i`
- `hρ : ∀ (i : ι), 0 ≤ ρ i`

### `PhyslibColdAtoms.Correlations.DetectorBins.sum_share`

The fractions of the single counts sum to one.

```lean
theorem PhyslibColdAtoms.Correlations.DetectorBins.sum_share.{u_1} {ι : Type u_1} [Fintype ι] {a ρ : ι → ℝ}
  (h : 0 < PhyslibColdAtoms.Correlations.DetectorBins.singles a ρ) :
  ∑ i, PhyslibColdAtoms.Correlations.DetectorBins.share a ρ i = 1
```

Hypotheses:

- `h : 0 < PhyslibColdAtoms.Correlations.DetectorBins.singles a ρ`

### `PhyslibColdAtoms.Correlations.DetectorBins.measured_eq_average`

If the mean pair density is `ρ σ g`, the measured correlation is the
singles-weighted average of `g`. The identity allows dark points with zero pair
density. The weights are normalised whenever the summed singles are positive.

```lean
theorem PhyslibColdAtoms.Correlations.DetectorBins.measured_eq_average.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) (ρ : ι → ℝ) (σ : κ → ℝ)
  (C g : ι → κ → ℝ) (h : ∀ (i : ι) (j : κ), C i j = ρ i * σ j * g i j) :
  PhyslibColdAtoms.Correlations.DetectorBins.measured a b ρ σ C =
    PhyslibColdAtoms.Correlations.DetectorBins.average a b ρ σ g
```

Hypotheses:

- `h : ∀ (i : ι) (j : κ), C i j = ρ i * σ j * g i j`

### `PhyslibColdAtoms.Correlations.DetectorBins.measured_eq_local`

For positive local densities the local correlations are recovered by
dividing the pair density by the product of the two densities.

```lean
theorem PhyslibColdAtoms.Correlations.DetectorBins.measured_eq_local.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) {ρ : ι → ℝ} {σ : κ → ℝ}
  (hρ : ∀ (i : ι), 0 < ρ i) (hσ : ∀ (j : κ), 0 < σ j) (C : ι → κ → ℝ) :
  PhyslibColdAtoms.Correlations.DetectorBins.measured a b ρ σ C =
    PhyslibColdAtoms.Correlations.DetectorBins.average a b ρ σ fun i j => C i j / (ρ i * σ j)
```

Hypotheses:

- `hρ : ∀ (i : ι), 0 < ρ i`
- `hσ : ∀ (j : κ), 0 < σ j`

### `PhyslibColdAtoms.Correlations.DetectorBins.measured_scale`

Uniform efficiency factors in the two arms cancel independently.

```lean
theorem PhyslibColdAtoms.Correlations.DetectorBins.measured_scale.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : κ → ℝ) (ρ : ι → ℝ) (σ : κ → ℝ) (C : ι → κ → ℝ) {u v : ℝ}
  (hu : 0 < u) (hv : 0 < v) :
  PhyslibColdAtoms.Correlations.DetectorBins.measured (fun i => u * a i) (fun j => v * b j) ρ σ C =
    PhyslibColdAtoms.Correlations.DetectorBins.measured a b ρ σ C
```

Hypotheses:

- `hu : 0 < u`
- `hv : 0 < v`

### `PhyslibColdAtoms.Correlations.DetectorBins.average_bounds`

If all local correlations lie in an interval, so does the bin average.

```lean
theorem PhyslibColdAtoms.Correlations.DetectorBins.average_bounds.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [Fintype κ] {a ρ : ι → ℝ} {b σ : κ → ℝ} (ha : ∀ (i : ι), 0 ≤ a i)
  (hb : ∀ (j : κ), 0 ≤ b j) (hρ : ∀ (i : ι), 0 ≤ ρ i) (hσ : ∀ (j : κ), 0 ≤ σ j)
  (hx : 0 < PhyslibColdAtoms.Correlations.DetectorBins.singles a ρ)
  (hy : 0 < PhyslibColdAtoms.Correlations.DetectorBins.singles b σ) {g : ι → κ → ℝ} {l u : ℝ}
  (hg : ∀ (i : ι) (j : κ), g i j ∈ Set.Icc l u) :
  PhyslibColdAtoms.Correlations.DetectorBins.average a b ρ σ g ∈ Set.Icc l u
```

Hypotheses:

- `ha : ∀ (i : ι), 0 ≤ a i`
- `hb : ∀ (j : κ), 0 ≤ b j`
- `hρ : ∀ (i : ι), 0 ≤ ρ i`
- `hσ : ∀ (j : κ), 0 ≤ σ j`
- `hx : 0 < PhyslibColdAtoms.Correlations.DetectorBins.singles a ρ`
- `hy : 0 < PhyslibColdAtoms.Correlations.DetectorBins.singles b σ`
- `hg : ∀ (i : ι) (j : κ), g i j ∈ Set.Icc l u`

### `PhyslibColdAtoms.Correlations.DetectorBins.point_response`

A single sample in each arm recovers the local correlation, with arbitrary
positive detector efficiencies and densities.

```lean
theorem PhyslibColdAtoms.Correlations.DetectorBins.point_response {a b ρ σ : ℝ} (ha : 0 < a) (hb : 0 < b)
  (hρ : 0 < ρ) (hσ : 0 < σ) (g : ℝ) :
  (PhyslibColdAtoms.Correlations.DetectorBins.measured (fun x => a) (fun x => b) (fun x => ρ)
      (fun x => σ) fun x x_1 => ρ * σ * g) =
    g
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`
- `hρ : 0 < ρ`
- `hσ : 0 < σ`

## Limits of local counts

### `PhyslibColdAtoms.Correlations.DetectorBins.tendsto_measured`

If the local densities have positive limits, the measured correlation tends
to the weighted mean of the local limits. There is no positivity requirement
on each finite approximation. A sample may initially receive no particles.

```lean
theorem PhyslibColdAtoms.Correlations.DetectorBins.tendsto_measured.{u_1, u_2, u_3} {ι : Type u_1}
  {κ : Type u_2} [Fintype ι] [Fintype κ] {α : Type u_3} {l : Filter α} {a ρ : ι → ℝ} {b σ : κ → ℝ}
  {g : ι → κ → ℝ} {u : α → ι → ℂ} {v : α → κ → ℂ} {C : α → ι → κ → ℂ}
  (ha : PhyslibColdAtoms.Correlations.DetectorBins.Active a)
  (hb : PhyslibColdAtoms.Correlations.DetectorBins.Active b) (hρ : ∀ (i : ι), 0 < ρ i)
  (hσ : ∀ (j : κ), 0 < σ j) (hu : ∀ (i : ι), Filter.Tendsto (fun s => u s i) l (nhds ↑(ρ i)))
  (hv : ∀ (j : κ), Filter.Tendsto (fun s => v s j) l (nhds ↑(σ j)))
  (hg : ∀ (i : ι) (j : κ), Filter.Tendsto (fun s => C s i j / (u s i * v s j)) l (nhds ↑(g i j))) :
  Filter.Tendsto
    (fun s =>
      PhyslibColdAtoms.Correlations.DetectorBins.measured a b (fun i => (u s i).re)
        (fun j => (v s j).re) fun i j => (C s i j).re)
    l (nhds (PhyslibColdAtoms.Correlations.DetectorBins.average a b ρ σ g))
```

Hypotheses:

- `ha : PhyslibColdAtoms.Correlations.DetectorBins.Active a`
- `hb : PhyslibColdAtoms.Correlations.DetectorBins.Active b`
- `hρ : ∀ (i : ι), 0 < ρ i`
- `hσ : ∀ (j : κ), 0 < σ j`
- `hu : ∀ (i : ι), Filter.Tendsto (fun s => u s i) l (nhds ↑(ρ i))`
- `hv : ∀ (j : κ), Filter.Tendsto (fun s => v s j) l (nhds ↑(σ j))`
- `hg : ∀ (i : ι) (j : κ), Filter.Tendsto (fun s => C s i j / (u s i * v s j)) l (nhds ↑(g i j))`

## Thermal counts after release

### `PhyslibColdAtoms.Correlations.DetectorBins.thermalBins`

Normal-ordered coincidences and singles of a field in the thermal state.
The responses act on the counts before normalisation.

```lean
def PhyslibColdAtoms.Correlations.DetectorBins.thermalBins.{u_1, u_2, u_3, u_4, u_6} {ι : Type u_1}
  {κ : Type u_2} [Fintype ι] [Fintype κ] {B : Type u_3} {F : Type u_4} {X : Type u_6} (a : ι → ℝ)
  (b : κ → ℝ) (p : ι → X) (q : κ → X) (x : B → ℝ) (y : F → ℝ)
  (ψd ψ : X → Module.End ℂ (PhyslibQuantumMechanics.ManyParticles.Fock B F)) : ℝ
```

Definition:

```lean
def thermalBins (a : ι → ℝ) (b : κ → ℝ) (p : ι → X) (q : κ → X) (x : B → ℝ) (y : F → ℝ)
    (ψd ψ : X → Module.End ℂ (Fock B F)) : ℝ :=
  measured a b (fun i => (Fock.thermalMean x y (ψd (p i) * ψ (p i))).re)
    (fun j => (Fock.thermalMean x y (ψd (q j) * ψ (q j))).re)
    (fun i j => (Fock.thermalMean x y (ψd (p i) * ψd (q j) * ψ (q j) * ψ (p i))).re)
```

### `PhyslibColdAtoms.Correlations.DetectorBins.flightDensity`

Local density after release, with the volume factor from free expansion.

```lean
def PhyslibColdAtoms.Correlations.DetectorBins.flightDensity {d : ℕ}
  (T : PhyslibColdAtoms.HarmonicTrap d) (kT z t ε : ℝ) (r : Fin d → ℝ) : ℝ
```

Definition:

```lean
def flightDensity (T : HarmonicTrap d) (kT z t ε : ℝ) (r : Fin d → ℝ) : ℝ :=
  (∏ i, growth (T.ω i) t)⁻¹ * cloudSum (trapLength T) (quantumFactor T kT) ε z
    (shrink T t r) (shrink T t r)
```

### `PhyslibColdAtoms.Correlations.DetectorBins.exchange`

Exchange term at the two positions after the flight.

```lean
def PhyslibColdAtoms.Correlations.DetectorBins.exchange {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kT z t ε : ℝ) (r s : Fin d → ℝ) : ℝ
```

Definition:

```lean
def exchange (T : HarmonicTrap d) (kT z t ε : ℝ) (r s : Fin d → ℝ) : ℝ :=
  coherence (trapLength T) (quantumFactor T kT) ε z (shrink T t r) (shrink T t s)
```

### `PhyslibColdAtoms.Correlations.DetectorBins.tendsto_bins_bose`

For bosons the count ratio tends to the average of `1 + |g⁽¹⁾|²` over
the bins. The weights contain the densities of the actual expanding cloud.

```lean
theorem PhyslibColdAtoms.Correlations.DetectorBins.tendsto_bins_bose.{u_1, u_2, u_5} {ι : Type u_1}
  {κ : Type u_2} [Fintype ι] [Fintype κ] {K : Type u_5} {d : ℕ}
  {T : PhyslibColdAtoms.HarmonicTrap d} {kT z : ℝ} (e : K ≃ (Fin d → ℕ)) (t : ℝ) (p : ι → Fin d → ℝ)
  (q : κ → Fin d → ℝ) {a : ι → ℝ} {b : κ → ℝ} [DecidableEq K] (hT : 0 < kT) (hz : 0 < z)
  (hz1 : z < 1) (ha : PhyslibColdAtoms.Correlations.DetectorBins.Active a)
  (hb : PhyslibColdAtoms.Correlations.DetectorBins.Active b) :
  Filter.Tendsto
    (fun S =>
      PhyslibColdAtoms.Correlations.DetectorBins.thermalBins a b p q
        (fun k => PhyslibColdAtoms.Correlations.levelFactor T kT z (e k)) (fun x => 0)
        (PhyslibQuantumMechanics.ManyParticles.fieldDag S
          (PhyslibColdAtoms.Correlations.flightWave T t e)
          PhyslibQuantumMechanics.ManyParticles.Fock.raise)
        (PhyslibQuantumMechanics.ManyParticles.field S
          (PhyslibColdAtoms.Correlations.flightWave T t e)
          PhyslibQuantumMechanics.ManyParticles.Fock.lower))
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.Correlations.DetectorBins.average a b
        (PhyslibColdAtoms.Correlations.DetectorBins.flightDensity T kT z t 1 ∘ p)
        (PhyslibColdAtoms.Correlations.DetectorBins.flightDensity T kT z t 1 ∘ q) fun i j =>
        1 + PhyslibColdAtoms.Correlations.DetectorBins.exchange T kT z t 1 (p i) (q j)))
```

Hypotheses:

- `hT : 0 < kT`
- `hz : 0 < z`
- `hz1 : z < 1`
- `ha : PhyslibColdAtoms.Correlations.DetectorBins.Active a`
- `hb : PhyslibColdAtoms.Correlations.DetectorBins.Active b`

### `PhyslibColdAtoms.Correlations.DetectorBins.tendsto_bins_fermi`

For fermions the count ratio tends to the average of `1 - |g⁽¹⁾|²`.
The two bins may overlap or even coincide.

```lean
theorem PhyslibColdAtoms.Correlations.DetectorBins.tendsto_bins_fermi.{u_1, u_2, u_5} {ι : Type u_1}
  {κ : Type u_2} [Fintype ι] [Fintype κ] {K : Type u_5} {d : ℕ}
  {T : PhyslibColdAtoms.HarmonicTrap d} {kT z : ℝ} (e : K ≃ (Fin d → ℕ)) (t : ℝ) (p : ι → Fin d → ℝ)
  (q : κ → Fin d → ℝ) {a : ι → ℝ} {b : κ → ℝ} [LinearOrder K] (hT : 0 < kT) (hz : 0 < z)
  (hz1 : z < 1) (ha : PhyslibColdAtoms.Correlations.DetectorBins.Active a)
  (hb : PhyslibColdAtoms.Correlations.DetectorBins.Active b) :
  Filter.Tendsto
    (fun S =>
      PhyslibColdAtoms.Correlations.DetectorBins.thermalBins a b p q (fun x => 0)
        (fun k => PhyslibColdAtoms.Correlations.levelFactor T kT z (e k))
        (PhyslibQuantumMechanics.ManyParticles.fieldDag S
          (PhyslibColdAtoms.Correlations.flightWave T t e)
          PhyslibQuantumMechanics.ManyParticles.Fock.fill)
        (PhyslibQuantumMechanics.ManyParticles.field S
          (PhyslibColdAtoms.Correlations.flightWave T t e)
          PhyslibQuantumMechanics.ManyParticles.Fock.empty))
    Filter.atTop
    (nhds
      (PhyslibColdAtoms.Correlations.DetectorBins.average a b
        (PhyslibColdAtoms.Correlations.DetectorBins.flightDensity T kT z t (-1) ∘ p)
        (PhyslibColdAtoms.Correlations.DetectorBins.flightDensity T kT z t (-1) ∘ q) fun i j =>
        1 - PhyslibColdAtoms.Correlations.DetectorBins.exchange T kT z t (-1) (p i) (q j)))
```

Hypotheses:

- `hT : 0 < kT`
- `hz : 0 < z`
- `hz1 : z < 1`
- `ha : PhyslibColdAtoms.Correlations.DetectorBins.Active a`
- `hb : PhyslibColdAtoms.Correlations.DetectorBins.Active b`
