# Coincidences in a trial with several pairs

Module `PhyslibColdAtoms.Scattering.SeveralPairs`, source [`PhyslibColdAtoms/Scattering/SeveralPairs.lean`](../../../PhyslibColdAtoms/Scattering/SeveralPairs.lean).

## Overview

One trial holds `n` independent pairs. A detector doesn't know which atoms belong together, so a coincidence can join two atoms of
different pairs. The number `n` changes from trial to trial.

## Key results

* `lintegral_coincidences` : **the mean number of coincidences for `n` pairs** is `n` times the chance of a true one, plus `n(n - 1)` times
  the chance for two atoms that don't know of each other.
* `meanCount_eq` : the same for any distribution of `n`.
* `means_poisson` : for a Poisson distribution with the mean `m`, `⟨n(n - 1)⟩ = m⟨n⟩`.
* `accidental_bellS` : with `r` accidental coincidences for each true one, `S` is at least `(S₁ - 4r)/(1 + r)`.

## Hypotheses

The pairs are independent of each other and all have the same state.

### `PhyslibColdAtoms.Scattering.map_two_pairs`

Two atoms from different pairs are independent of each other.

```lean
theorem PhyslibColdAtoms.Scattering.map_two_pairs.{u_1, u_2, u_3} {X : Type u_1} {Y : Type u_2}
  {ι : Type u_3} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
  (μ : MeasureTheory.Measure (X × Y)) [MeasureTheory.IsProbabilityMeasure μ] {a b : ι}
  (hab : a ≠ b) :
  MeasureTheory.Measure.map (fun z => ((z a).1, (z b).2)) (MeasureTheory.Measure.pi fun x => μ) =
    μ.fst.prod μ.snd
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hab : a ≠ b`

### `PhyslibColdAtoms.Scattering.lintegral_coincidences`

**The coincidences in a trial with several independent pairs.** `μ` says where the two atoms of one pair are found, and `w` how likely
two atoms found at `x` and `y` are counted together. Each pair gives its true coincidences. Two atoms of different pairs give the
accidental ones, which only know where each atom is found by itself.

```lean
theorem PhyslibColdAtoms.Scattering.lintegral_coincidences.{u_1, u_2, u_3} {X : Type u_1} {Y : Type u_2}
  {ι : Type u_3} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι] [DecidableEq ι]
  (μ : MeasureTheory.Measure (X × Y)) [MeasureTheory.IsProbabilityMeasure μ] {w : X × Y → ENNReal}
  (hw : Measurable w) :
  (∫⁻ (z : ι → X × Y), ∑ a, ∑ b, w ((z a).1, (z b).2) ∂MeasureTheory.Measure.pi fun x => μ) =
    ↑(Fintype.card ι) * ∫⁻ (y : X × Y), w y ∂μ +
      ↑(Fintype.card ι * (Fintype.card ι - 1)) * ∫⁻ (y : X × Y), w y ∂μ.fst.prod μ.snd
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hw : Measurable w`

### `PhyslibColdAtoms.Scattering.meanPairs`

The mean number of pairs in a trial, if `ρ` is the distribution of their number.

```lean
def PhyslibColdAtoms.Scattering.meanPairs (ρ : MeasureTheory.Measure ℕ) : ENNReal
```

Definition:

```lean
noncomputable def meanPairs (ρ : Measure ℕ) : ℝ≥0∞ := ∫⁻ n, n ∂ρ
```

### `PhyslibColdAtoms.Scattering.meanOthers`

The mean of `n(n - 1)`, the number of ways to take one atom each from two different pairs.

```lean
def PhyslibColdAtoms.Scattering.meanOthers (ρ : MeasureTheory.Measure ℕ) : ENNReal
```

Definition:

```lean
noncomputable def meanOthers (ρ : Measure ℕ) : ℝ≥0∞ := ∫⁻ n, (n * (n - 1) : ℕ) ∂ρ
```

### `PhyslibColdAtoms.Scattering.meanCount`

**The mean number of coincidences in a trial** with a random number of independent pairs.

```lean
def PhyslibColdAtoms.Scattering.meanCount.{u_1, u_2} {X : Type u_1} {Y : Type u_2} [MeasurableSpace X]
  [MeasurableSpace Y] (ρ : MeasureTheory.Measure ℕ) (μ : MeasureTheory.Measure (X × Y))
  (w : X × Y → ENNReal) : ENNReal
```

Definition:

```lean
noncomputable def meanCount {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure ℕ) (μ : Measure (X × Y)) (w : X × Y → ℝ≥0∞) :
    ℝ≥0∞ := ∫⁻ n, ∫⁻ z, ∑ a : Fin n, ∑ b : Fin n, w ((z a).1, (z b).2) ∂(Measure.pi fun _ : Fin n => μ) ∂ρ
```

### `PhyslibColdAtoms.Scattering.meanCount_eq`

True and accidental coincidences for any distribution of the number of pairs.

```lean
theorem PhyslibColdAtoms.Scattering.meanCount_eq.{u_1, u_2} {X : Type u_1} {Y : Type u_2}
  [MeasurableSpace X] [MeasurableSpace Y] (ρ : MeasureTheory.Measure ℕ)
  (μ : MeasureTheory.Measure (X × Y)) [MeasureTheory.IsProbabilityMeasure μ] {w : X × Y → ENNReal}
  (hw : Measurable w) :
  PhyslibColdAtoms.Scattering.meanCount ρ μ w =
    PhyslibColdAtoms.Scattering.meanPairs ρ * ∫⁻ (y : X × Y), w y ∂μ +
      PhyslibColdAtoms.Scattering.meanOthers ρ * ∫⁻ (y : X × Y), w y ∂μ.fst.prod μ.snd
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hw : Measurable w`

### `PhyslibColdAtoms.Scattering.means_poisson`

**For a Poisson distribution with the mean `m` the mean of `n(n - 1)` is `m²`**, so each pair meets `m` others on average.

```lean
theorem PhyslibColdAtoms.Scattering.means_poisson {ρ : MeasureTheory.Measure ℕ} {m : ℝ} (hm : 0 ≤ m)
  (h : ∀ (n : ℕ), ρ {n} = ENNReal.ofReal (Real.exp (-m) * m ^ n / ↑n.factorial)) :
  PhyslibColdAtoms.Scattering.meanPairs ρ = ENNReal.ofReal m ∧
    PhyslibColdAtoms.Scattering.meanOthers ρ =
      ENNReal.ofReal m * PhyslibColdAtoms.Scattering.meanPairs ρ
```

Hypotheses:

- `hm : 0 ≤ m`
- `h : ∀ (n : ℕ), ρ {n} = ENNReal.ofReal (Real.exp (-m) * m ^ n / ↑n.factorial)`

### `PhyslibColdAtoms.Scattering.accidental_bellS`

The accidental coincidences in the numbers of `S`: `r` accidental ones for each true one.

```lean
theorem PhyslibColdAtoms.Scattering.accidental_bellS {C C' : ℝ → ℝ → ℝ} {T T' r : ℝ} (hT : 0 < T)
  (hr : T' = r * T) (hr0 : 0 ≤ r) (h : ∀ (φ₁ φ₂ : ℝ), |C' φ₁ φ₂| ≤ T') (a₀ a₁ b₀ b₁ : ℝ) :
  (PhyslibQuantumMechanics.Bell.bellS (fun φ₁ φ₂ => C φ₁ φ₂ / T) a₀ a₁ b₀ b₁ - 4 * r) / (1 + r) ≤
    PhyslibQuantumMechanics.Bell.bellS (fun φ₁ φ₂ => (C φ₁ φ₂ + C' φ₁ φ₂) / (T + T')) a₀ a₁ b₀ b₁
```

Hypotheses:

- `hT : 0 < T`
- `hr : T' = r * T`
- `hr0 : 0 ≤ r`
- `h : ∀ (φ₁ φ₂ : ℝ), |C' φ₁ φ₂| ≤ T'`
