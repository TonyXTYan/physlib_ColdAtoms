# The thermal state under the projected equation, and noise that keeps the number of atoms

Module `PhyslibColdAtoms.ClassicalField.ThermalFlow`, source [`PhyslibColdAtoms/ClassicalField/ThermalFlow.lean`](../../../PhyslibColdAtoms/ClassicalField/ThermalFlow.lean).

## Overview

First the projected Gross-Pitaevskii equation without damping and noise: it has exactly one solution
from every initial field, for all times, and this motion leaves the thermal state as it is.

Then energy damping, the second kind of noise in the stochastic projected equation. It turns the phases
of the field, `dc = i Aₖc ∘ dWₖ + …` with Hermitian matrices `Aₖ`, for example
`(Aₖ)ᵢⱼ = ∫ φᵢ* uₖ φⱼ` with real functions `uₖ`. It never changes the number of atoms.

## Key results

* `Modes.exists_projected_flow` : existence for all times, uniqueness, conservation of energy and number,
  and conservation of volume in the space of amplitudes.
* `Modes.gibbs`, `Modes.measurePreserving_gibbs` : the thermal state as a probability measure, and
  **the projected equation keeps it exactly**.
* `phaseKick`, `scattering_regular`, `scattering_stationary` : energy damping keeps the thermal state.
* `scattering_number` : but the average of any function of the number of atoms never changes. So energy
  damping alone does not bring the field to the thermal state at a chemical potential.

## A. The projected equation

### `PhyslibColdAtoms.ClassicalField.contDiff_number`

```lean
theorem PhyslibColdAtoms.ClassicalField.contDiff_number.{u_2} {ι : Type u_2} [Fintype ι] :
  ContDiff ℝ 1 PhyslibColdAtoms.ClassicalField.number
```

### `PhyslibColdAtoms.ClassicalField.isBounded_number_le`

Only a bounded set of fields has at most `r` atoms.

```lean
theorem PhyslibColdAtoms.ClassicalField.isBounded_number_le.{u_2} {ι : Type u_2} [Fintype ι] (r : ℝ) :
  Bornology.IsBounded {c | PhyslibColdAtoms.ClassicalField.number c ≤ r}
```

### `PhyslibColdAtoms.ClassicalField.Modes.exists_projected_flow`

**The projected Gross-Pitaevskii equation has one solution for all times from every field**, it
conserves the energy and the number of atoms, and it keeps volumes in the space of amplitudes. This
holds for either sign of `g`.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.exists_projected_flow.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (hbar : ℝ) :
  ∃ Φ,
    (∀ (c : ι → ℂ), Φ 0 c = c ∧ F.Solves hbar fun t => Φ t c) ∧
      (∀ (t : ℝ) (c : ι → ℂ),
          F.energy (Φ t c) = F.energy c ∧
            PhyslibColdAtoms.ClassicalField.number (Φ t c) =
              PhyslibColdAtoms.ClassicalField.number c) ∧
        (∀ (t : ℝ),
            MeasureTheory.MeasurePreserving (Φ t) MeasureTheory.volume MeasureTheory.volume) ∧
          ∀ (α : ℝ → ι → ℂ), F.Solves hbar α → ∀ (t : ℝ), α t = Φ t (α 0)
```

### `PhyslibColdAtoms.ClassicalField.Modes.gibbs`

The thermal state of the classical field as a measure, `e^{-K/kT}/Z`.

```lean
def PhyslibColdAtoms.ClassicalField.Modes.gibbs.{u_1, u_2} {Ω : Type u_1} {ι : Type u_2}
  [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (kT : ℝ) : MeasureTheory.Measure (ι → ℂ)
```

Definition:

```lean
noncomputable def gibbs (kT : ℝ) : Measure (ι → ℂ) :=
  volume.withDensity fun c =>
    ENNReal.ofReal (exp (-(kT⁻¹ * F.energy c)) / partition volume fun c => kT⁻¹ * F.energy c)
```

### `PhyslibColdAtoms.ClassicalField.Modes.isProbabilityMeasure_gibbs`

The thermal state is a probability distribution: the partition function is finite.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.isProbabilityMeasure_gibbs.{u_1, u_2} {Ω : Type u_1}
  {ι : Type u_2} [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (hF : F.Stable) {kT : ℝ} (hT : 0 < kT) :
  MeasureTheory.IsProbabilityMeasure (F.gibbs kT)
```

Hypotheses:

- `hF : F.Stable`
- `hT : 0 < kT`

### `PhyslibColdAtoms.ClassicalField.Modes.measurePreserving_gibbs`

**The projected equation keeps the thermal state exactly.** `Φ` is any map that keeps the energy and
the volume, such as the motion for a time `t` in `exists_projected_flow`.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.measurePreserving_gibbs.{u_1, u_2} {Ω : Type u_1}
  {ι : Type u_2} [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω} [Fintype ι] [DecidableEq ι]
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (kT : ℝ) {Φ : (ι → ℂ) → ι → ℂ}
  (hE : ∀ (c : ι → ℂ), F.energy (Φ c) = F.energy c)
  (hΦ : MeasureTheory.MeasurePreserving Φ MeasureTheory.volume MeasureTheory.volume) :
  MeasureTheory.MeasurePreserving Φ (F.gibbs kT) (F.gibbs kT)
```

Hypotheses:

- `hE : ∀ (c : ι → ℂ), F.energy (Φ c) = F.energy c`
- `hΦ : MeasureTheory.MeasurePreserving Φ MeasureTheory.volume MeasureTheory.volume`

## B. Noise that turns phases

### `PhyslibColdAtoms.ClassicalField.phaseKick`

The direction `i A c` in the space of amplitudes, for a matrix `A`.

```lean
def PhyslibColdAtoms.ClassicalField.phaseKick.{u_2} {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  (A : Matrix ι ι ℂ) : (ι → ℂ) →L[ℝ] ι → ℂ
```

Definition:

```lean
noncomputable def phaseKick (A : Matrix ι ι ℂ) : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  LinearMap.toContinuousLinearMap ((I • Matrix.toLin' A : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)).restrictScalars ℝ)
```

### `PhyslibColdAtoms.ClassicalField.phaseKick_apply`

```lean
theorem PhyslibColdAtoms.ClassicalField.phaseKick_apply.{u_2} {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  (A : Matrix ι ι ℂ) (c : ι → ℂ) (i : ι) :
  (PhyslibColdAtoms.ClassicalField.phaseKick A) c i = Complex.I * ∑ j, A i j * c j
```

### `PhyslibColdAtoms.ClassicalField.sum_conj_phaseKick`

Turning phases conserves the number of atoms, for Hermitian `A`.

```lean
theorem PhyslibColdAtoms.ClassicalField.sum_conj_phaseKick.{u_2} {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ι → ℂ) :
  ∑ i, ((starRingEnd ℂ) (c i) * (PhyslibColdAtoms.ClassicalField.phaseKick A) c i).re = 0
```

Hypotheses:

- `hA : A.IsHermitian`

### `PhyslibColdAtoms.ClassicalField.divergence_phaseKick`

```lean
theorem PhyslibColdAtoms.ClassicalField.divergence_phaseKick.{u_2} {ι : Type u_2} [Fintype ι]
  [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ι → ℂ) :
  PhyslibColdAtoms.ClassicalField.divergence
      (fun c => (PhyslibColdAtoms.ClassicalField.phaseKick A) c) c =
    0
```

Hypotheses:

- `hA : A.IsHermitian`

### `PhyslibColdAtoms.ClassicalField.scattering`

Energy damping: damping and noise along `i Aₖ c`, with strengths `Dₖ` and friction `Dₖ/kT`.

```lean
def PhyslibColdAtoms.ClassicalField.scattering.{u_2, u_3} {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {κ : Type u_3} (hbar kT : ℝ) (A : κ → Matrix ι ι ℂ) (D : κ → ℝ) (K : (ι → ℂ) → ℝ) :
  PhyslibColdAtoms.ClassicalField.Dynamics κ (ι → ℂ)
```

Definition:

```lean
noncomputable def scattering (hbar kT : ℝ) (A : κ → Matrix ι ι ℂ) (D : κ → ℝ) (K : (ι → ℂ) → ℝ) :
    Dynamics κ (ι → ℂ) where
  stream := hamiltonField hbar K
  dir k c := phaseKick (A k) c
  friction k := kT⁻¹ * D k
  noise := D
```

### `PhyslibColdAtoms.ClassicalField.scattering_regular`

```lean
theorem PhyslibColdAtoms.ClassicalField.scattering_regular.{u_2, u_3} {ι : Type u_2} [Fintype ι]
  [DecidableEq ι] {κ : Type u_3} {K : (ι → ℂ) → ℝ} {A : κ → Matrix ι ι ℂ} {D : κ → ℝ} (hbar kT : ℝ)
  (hA : ∀ (k : κ), (A k).IsHermitian) (hK : Function.HasTemperateGrowth K) :
  (PhyslibColdAtoms.ClassicalField.scattering hbar kT A D K).Regular K
```

Hypotheses:

- `hA : ∀ (k : κ), (A k).IsHermitian`
- `hK : Function.HasTemperateGrowth K`

### `PhyslibColdAtoms.ClassicalField.scattering_stationary`

Energy damping keeps the thermal state `e^{-K/kT}`.

```lean
theorem PhyslibColdAtoms.ClassicalField.scattering_stationary.{u_2, u_3} {ι : Type u_2} [Fintype ι]
  [DecidableEq ι] {κ : Type u_3} [Fintype κ] {K : (ι → ℂ) → ℝ} {A : κ → Matrix ι ι ℂ} {D : κ → ℝ}
  (hbar kT : ℝ) (hA : ∀ (k : κ), (A k).IsHermitian) (hK : Function.HasTemperateGrowth K)
  (c : ι → ℂ) :
  (PhyslibColdAtoms.ClassicalField.scattering hbar kT A D K).fokkerPlanck K
      (PhyslibColdAtoms.ClassicalField.weight kT⁻¹ K) c =
    0
```

Hypotheses:

- `hA : ∀ (k : κ), (A k).IsHermitian`
- `hK : Function.HasTemperateGrowth K`

### `PhyslibColdAtoms.ClassicalField.scattering_number`

**Energy damping alone never thermalises the number of atoms**: the average of any function of that
number stays what it was.

```lean
theorem PhyslibColdAtoms.ClassicalField.scattering_number.{u_2, u_3} {ι : Type u_2} [Fintype ι]
  [DecidableEq ι] {κ : Type u_3} [Fintype κ] {K : (ι → ℂ) → ℝ} {A : κ → Matrix ι ι ℂ} {D : κ → ℝ}
  (hbar : ℝ) {kT : ℝ} (hT : 0 < kT) (hA : ∀ (k : κ), (A k).IsHermitian)
  (hU : PhyslibColdAtoms.ClassicalField.Confined fun c => kT⁻¹ * K c)
  (hθ : ∀ (θ : ℝ) (c : ι → ℂ), (K fun i => Complex.exp (↑θ * Complex.I) * c i) = K c) {f : ℝ → ℝ}
  (hf : Function.HasTemperateGrowth f) {h : ℝ → (ι → ℂ) → ℝ}
  (hh :
    PhyslibColdAtoms.ClassicalField.IsSolution
      (PhyslibColdAtoms.ClassicalField.scattering hbar kT A D K) (fun c => kT⁻¹ * K c) h)
  {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
  ∫ (c : ι → ℂ), f (PhyslibColdAtoms.ClassicalField.number c) * h s c * Real.exp (-(kT⁻¹ * K c)) =
    ∫ (c : ι → ℂ), f (PhyslibColdAtoms.ClassicalField.number c) * h t c * Real.exp (-(kT⁻¹ * K c))
```

Hypotheses:

- `hT : 0 < kT`
- `hA : ∀ (k : κ), (A k).IsHermitian`
- `hU : PhyslibColdAtoms.ClassicalField.Confined fun c => kT⁻¹ * K c`
- `hθ : ∀ (θ : ℝ) (c : ι → ℂ), (K fun i => Complex.exp (↑θ * Complex.I) * c i) = K c`
- `hf : Function.HasTemperateGrowth f`
- `hh : PhyslibColdAtoms.ClassicalField.IsSolution (PhyslibColdAtoms.ClassicalField.scattering hbar kT A D K) (fun c => kT⁻¹ * K c) h`
- `hs : 0 < s`
- `ht : 0 < t`
