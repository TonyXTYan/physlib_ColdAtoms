# The classical field without interactions, solved

Module `PhyslibColdAtoms.ClassicalField.IdealModes`, source [`PhyslibColdAtoms/ClassicalField/IdealModes.lean`](../../../PhyslibColdAtoms/ClassicalField/IdealModes.lean).

## Overview

Without interactions each amplitude obeys `dc = -(G + i/ħ)Δ c dt + dη`, with `Δ = ε - μ` and
`⟨|dη|²⟩ = 2G kT dt`. This is an Ornstein-Uhlenbeck process, and its distribution is known in closed form.

## Key results

* `gaussian_fokkerPlanck` : **the explicit solution**. A Gaussian with the centre
  `mᵢ(t) = e^{-(Gᵢ + i/ħ)Δᵢt} mᵢ(0)` and the mean square width `sᵢ(t) = nᵢ + (sᵢ(0) - nᵢ)e^{-2GᵢΔᵢt}`,
  `nᵢ = kT/Δᵢ`, solves the Fokker-Planck equation. The start `sᵢ(0) = 0` is a field known exactly.
* `integral_gaussian`, `tendsto_gaussian` : it has total probability one, and at each point it tends to
  the thermal state `∏ᵢ e^{-|cᵢ|²/nᵢ}/(πnᵢ)`.
* `ideal_approach` : for *every* solution the average of `|cᵢ|²` approaches `kT/(εᵢ - μ)` exactly like
  `e^{-2Gᵢ(εᵢ - μ)t}`. So the levels closest to `μ` are the slowest.
* `isSolution_of_eigen`, `ideal_solution` : a solution in the sense of `IsSolution` that starts away from
  the thermal state, so the theorems about such solutions are not empty.

## A. The energy without interactions

### `PhyslibColdAtoms.ClassicalField.idealEnergy`

The energy `∑ᵢ Δᵢ|cᵢ|²`.

```lean
def PhyslibColdAtoms.ClassicalField.idealEnergy.{u_1} {ι : Type u_1} [Fintype ι] (Δ : ι → ℝ)
  (c : ι → ℂ) : ℝ
```

Definition:

```lean
noncomputable def idealEnergy (Δ : ι → ℝ) (c : ι → ℂ) : ℝ := ∑ i, Δ i * ‖c i‖ ^ 2
```

### `PhyslibColdAtoms.ClassicalField.coord`

The real part (`b = false`) or the imaginary part (`b = true`) of `cᵢ`.

```lean
def PhyslibColdAtoms.ClassicalField.coord.{u_1} {ι : Type u_1} (k : ι × Bool) : (ι → ℂ) →L[ℝ] ℝ
```

Definition:

```lean
noncomputable def coord (k : ι × Bool) : (ι → ℂ) →L[ℝ] ℝ :=
  (if k.2 then Complex.imCLM else Complex.reCLM).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) k.1)
```

### `PhyslibColdAtoms.ClassicalField.coord_false`

```lean
theorem PhyslibColdAtoms.ClassicalField.coord_false.{u_1} {ι : Type u_1} (i : ι) (c : ι → ℂ) :
  (PhyslibColdAtoms.ClassicalField.coord (i, false)) c = (c i).re
```

### `PhyslibColdAtoms.ClassicalField.coord_true`

```lean
theorem PhyslibColdAtoms.ClassicalField.coord_true.{u_1} {ι : Type u_1} (i : ι) (c : ι → ℂ) :
  (PhyslibColdAtoms.ClassicalField.coord (i, true)) c = (c i).im
```

### `PhyslibColdAtoms.ClassicalField.coord_unitDir`

```lean
theorem PhyslibColdAtoms.ClassicalField.coord_unitDir.{u_1} {ι : Type u_1} [DecidableEq ι] (k : ι × Bool) :
  (PhyslibColdAtoms.ClassicalField.coord k) (PhyslibColdAtoms.ClassicalField.unitDir k) = 1
```

### `PhyslibColdAtoms.ClassicalField.temperate_idealEnergy`

```lean
theorem PhyslibColdAtoms.ClassicalField.temperate_idealEnergy.{u_1} {ι : Type u_1} [Fintype ι] (Δ : ι → ℝ) :
  Function.HasTemperateGrowth (PhyslibColdAtoms.ClassicalField.idealEnergy Δ)
```

### `PhyslibColdAtoms.ClassicalField.along_idealEnergy`

```lean
theorem PhyslibColdAtoms.ClassicalField.along_idealEnergy.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (w : ι → ℝ) (k : ι × Bool) (c : ι → ℂ) :
  PhyslibColdAtoms.ClassicalField.along (fun x => PhyslibColdAtoms.ClassicalField.unitDir k)
      (PhyslibColdAtoms.ClassicalField.idealEnergy w) c =
    2 * w k.1 * (PhyslibColdAtoms.ClassicalField.coord k) c
```

### `PhyslibColdAtoms.ClassicalField.along_idealEnergy_sub`

```lean
theorem PhyslibColdAtoms.ClassicalField.along_idealEnergy_sub.{u_1} {ι : Type u_1} [Fintype ι]
  (X : (ι → ℂ) → ι → ℂ) (w : ι → ℝ) (c m : ι → ℂ) :
  PhyslibColdAtoms.ClassicalField.along X
      (fun c => PhyslibColdAtoms.ClassicalField.idealEnergy w (c - m)) c =
    2 * ∑ i, w i * ((starRingEnd ℂ) (c i - m i) * X c i).re
```

### `PhyslibColdAtoms.ClassicalField.along_unitDir_sub`

```lean
theorem PhyslibColdAtoms.ClassicalField.along_unitDir_sub.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (w : ι → ℝ) (k : ι × Bool) (c m : ι → ℂ) :
  PhyslibColdAtoms.ClassicalField.along (fun x => PhyslibColdAtoms.ClassicalField.unitDir k)
      (fun c => PhyslibColdAtoms.ClassicalField.idealEnergy w (c - m)) c =
    2 * w k.1 * (PhyslibColdAtoms.ClassicalField.coord k) (c - m)
```

### `PhyslibColdAtoms.ClassicalField.hamiltonField_ideal`

```lean
theorem PhyslibColdAtoms.ClassicalField.hamiltonField_ideal.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (hbar : ℝ) (Δ : ι → ℝ) (c : ι → ℂ) (i : ι) :
  PhyslibColdAtoms.ClassicalField.hamiltonField hbar (PhyslibColdAtoms.ClassicalField.idealEnergy Δ)
      c i =
    -(Complex.I / ↑hbar) * (↑(Δ i) * c i)
```

## B. The explicit solution

### `PhyslibColdAtoms.ClassicalField.gaussian`

A Gaussian in the space of amplitudes, `∏ᵢ e^{-|cᵢ - mᵢ|²/sᵢ}/(πsᵢ)`.

```lean
def PhyslibColdAtoms.ClassicalField.gaussian.{u_1} {ι : Type u_1} [Fintype ι] (m : ι → ℂ) (s : ι → ℝ)
  (c : ι → ℂ) : ℝ
```

Definition:

```lean
noncomputable def gaussian (m : ι → ℂ) (s : ι → ℝ) (c : ι → ℂ) : ℝ :=
  ∏ i, exp (-(‖c i - m i‖ ^ 2 / s i)) / (π * s i)
```

### `PhyslibColdAtoms.ClassicalField.gaussian_eq`

```lean
theorem PhyslibColdAtoms.ClassicalField.gaussian_eq.{u_1} {ι : Type u_1} [Fintype ι] (m : ι → ℂ) (s : ι → ℝ)
  (c : ι → ℂ) :
  PhyslibColdAtoms.ClassicalField.gaussian m s c =
    (∏ i, Real.pi * s i)⁻¹ *
      Real.exp (-PhyslibColdAtoms.ClassicalField.idealEnergy (fun i => (s i)⁻¹) (c - m))
```

### `PhyslibColdAtoms.ClassicalField.integral_gaussian`

The Gaussian has total probability one.

```lean
theorem PhyslibColdAtoms.ClassicalField.integral_gaussian.{u_1} {ι : Type u_1} [Fintype ι] (m : ι → ℂ)
  {s : ι → ℝ} (hs : ∀ (i : ι), 0 < s i) :
  ∫ (c : ι → ℂ), PhyslibColdAtoms.ClassicalField.gaussian m s c = 1
```

Hypotheses:

- `hs : ∀ (i : ι), 0 < s i`

### `PhyslibColdAtoms.ClassicalField.fokkerPlanck_gaussian`

The Fokker-Planck operator applied to a Gaussian.

```lean
theorem PhyslibColdAtoms.ClassicalField.fokkerPlanck_gaussian.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (hbar kT : ℝ) (G Δ : ι → ℝ) (m : ι → ℂ) (s : ι → ℝ) (c : ι → ℂ) :
  (PhyslibColdAtoms.ClassicalField.growth hbar kT G
          (PhyslibColdAtoms.ClassicalField.idealEnergy Δ)).fokkerPlanck
      (PhyslibColdAtoms.ClassicalField.idealEnergy Δ) (PhyslibColdAtoms.ClassicalField.gaussian m s)
      c =
    PhyslibColdAtoms.ClassicalField.gaussian m s c *
      ∑ i,
        (2 * (s i)⁻¹ * ((starRingEnd ℂ) (c i - m i) * (-(Complex.I / ↑hbar) * (↑(Δ i) * c i))).re +
          (2 * G i * Δ i - 2 * G i * kT * (s i)⁻¹ -
              2 * G i * Δ i * (s i)⁻¹ * ((starRingEnd ℂ) (c i - m i) * c i).re +
            2 * G i * kT * (s i)⁻¹ ^ 2 * ‖c i - m i‖ ^ 2))
```

### `PhyslibColdAtoms.ClassicalField.centre`

The centre of the distribution, `e^{-(Gᵢ + i/ħ)Δᵢt} mᵢ`.

```lean
def PhyslibColdAtoms.ClassicalField.centre.{u_1} {ι : Type u_1} (hbar : ℝ) (G Δ : ι → ℝ) (m : ι → ℂ)
  (t : ℝ) (i : ι) : ℂ
```

Definition:

```lean
noncomputable def centre (hbar : ℝ) (G Δ : ι → ℝ) (m : ι → ℂ) (t : ℝ) (i : ι) : ℂ :=
  Complex.exp (-((G i + I / hbar) * Δ i) * t) * m i
```

### `PhyslibColdAtoms.ClassicalField.width`

The mean square width of the distribution, `nᵢ + (sᵢ - nᵢ)e^{-2GᵢΔᵢt}` with `nᵢ = kT/Δᵢ`.

```lean
def PhyslibColdAtoms.ClassicalField.width.{u_1} {ι : Type u_1} (kT : ℝ) (G Δ s : ι → ℝ) (t : ℝ)
  (i : ι) : ℝ
```

Definition:

```lean
noncomputable def width (kT : ℝ) (G Δ s : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  kT / Δ i + (s i - kT / Δ i) * exp (-(2 * G i * Δ i * t))
```

### `PhyslibColdAtoms.ClassicalField.width_pos`

```lean
theorem PhyslibColdAtoms.ClassicalField.width_pos.{u_1} {ι : Type u_1} {kT : ℝ} (hT : 0 < kT)
  {G Δ s : ι → ℝ} (hG : ∀ (i : ι), 0 < G i) (hΔ : ∀ (i : ι), 0 < Δ i) (hs : ∀ (i : ι), 0 ≤ s i)
  {t : ℝ} (ht : 0 < t) (i : ι) : 0 < PhyslibColdAtoms.ClassicalField.width kT G Δ s t i
```

Hypotheses:

- `hT : 0 < kT`
- `hG : ∀ (i : ι), 0 < G i`
- `hΔ : ∀ (i : ι), 0 < Δ i`
- `hs : ∀ (i : ι), 0 ≤ s i`
- `ht : 0 < t`

### `PhyslibColdAtoms.ClassicalField.gaussian_fokkerPlanck`

**The explicit solution of the Fokker-Planck equation** without interactions, from any centre `m` and
any widths `s ≥ 0`. For `s = 0` the field is known exactly at the start.

```lean
theorem PhyslibColdAtoms.ClassicalField.gaussian_fokkerPlanck.{u_1} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (hbar : ℝ) {kT : ℝ} (hT : 0 < kT) {G Δ s : ι → ℝ} (hG : ∀ (i : ι), 0 < G i)
  (hΔ : ∀ (i : ι), 0 < Δ i) (hs : ∀ (i : ι), 0 ≤ s i) (m : ι → ℂ) {t : ℝ} (ht : 0 < t) (c : ι → ℂ) :
  HasDerivAt
    (fun t =>
      PhyslibColdAtoms.ClassicalField.gaussian (PhyslibColdAtoms.ClassicalField.centre hbar G Δ m t)
        (PhyslibColdAtoms.ClassicalField.width kT G Δ s t) c)
    ((PhyslibColdAtoms.ClassicalField.growth hbar kT G
          (PhyslibColdAtoms.ClassicalField.idealEnergy Δ)).fokkerPlanck
      (PhyslibColdAtoms.ClassicalField.idealEnergy Δ)
      (PhyslibColdAtoms.ClassicalField.gaussian
        (PhyslibColdAtoms.ClassicalField.centre hbar G Δ m t)
        (PhyslibColdAtoms.ClassicalField.width kT G Δ s t))
      c)
    t
```

Hypotheses:

- `hT : 0 < kT`
- `hG : ∀ (i : ι), 0 < G i`
- `hΔ : ∀ (i : ι), 0 < Δ i`
- `hs : ∀ (i : ι), 0 ≤ s i`
- `ht : 0 < t`

### `PhyslibColdAtoms.ClassicalField.tendsto_gaussian`

**The thermal state is reached**: at each point the explicit solution tends to
`∏ᵢ e^{-|cᵢ|²/nᵢ}/(πnᵢ)` with `nᵢ = kT/Δᵢ`.

```lean
theorem PhyslibColdAtoms.ClassicalField.tendsto_gaussian.{u_1} {ι : Type u_1} [Fintype ι] (hbar : ℝ)
  {kT : ℝ} (hT : 0 < kT) {G Δ : ι → ℝ} (hG : ∀ (i : ι), 0 < G i) (hΔ : ∀ (i : ι), 0 < Δ i)
  (s : ι → ℝ) (m c : ι → ℂ) :
  Filter.Tendsto
    (fun t =>
      PhyslibColdAtoms.ClassicalField.gaussian (PhyslibColdAtoms.ClassicalField.centre hbar G Δ m t)
        (PhyslibColdAtoms.ClassicalField.width kT G Δ s t) c)
    Filter.atTop (nhds (PhyslibColdAtoms.ClassicalField.gaussian 0 (fun i => kT / Δ i) c))
```

Hypotheses:

- `hT : 0 < kT`
- `hG : ∀ (i : ι), 0 < G i`
- `hΔ : ∀ (i : ι), 0 < Δ i`

## C. Every solution

### `PhyslibColdAtoms.ClassicalField.normSq_eq_ideal`

```lean
theorem PhyslibColdAtoms.ClassicalField.normSq_eq_ideal.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (i : ι) : (fun c => ‖c i‖ ^ 2) = PhyslibColdAtoms.ClassicalField.idealEnergy (Pi.single i 1)
```

### `PhyslibColdAtoms.ClassicalField.ideal_drift`

Damping and noise act on `|cᵢ|²` as `-2GᵢΔᵢ(|cᵢ|² - kT/Δᵢ)`, and the motion does not change it.

```lean
theorem PhyslibColdAtoms.ClassicalField.ideal_drift.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (hbar : ℝ) {kT : ℝ} (hT : kT ≠ 0) (G : ι → ℝ) {Δ : ι → ℝ} {i : ι} (hΔ : Δ i ≠ 0) (c : ι → ℂ) :
  PhyslibColdAtoms.ClassicalField.along
        (PhyslibColdAtoms.ClassicalField.growth hbar kT G
            (PhyslibColdAtoms.ClassicalField.idealEnergy Δ)).stream
        (fun c => ‖c i‖ ^ 2) c =
      0 ∧
    (PhyslibColdAtoms.ClassicalField.growth hbar kT G
            (PhyslibColdAtoms.ClassicalField.idealEnergy Δ)).drift
        (fun c => kT⁻¹ * PhyslibColdAtoms.ClassicalField.idealEnergy Δ c) (fun c => ‖c i‖ ^ 2) c =
      -(2 * G i * Δ i) * (‖c i‖ ^ 2 - kT / Δ i)
```

Hypotheses:

- `hT : kT ≠ 0`
- `hΔ : Δ i ≠ 0`

### `PhyslibColdAtoms.ClassicalField.PolyBound.loc_smul`

A bounded factor that depends on time only does no harm.

```lean
theorem PhyslibColdAtoms.ClassicalField.PolyBound.loc_smul.{u_2, u_4} {E : Type u_2} [NormedAddCommGroup E]
  {F : Type u_4} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : ℝ → ℝ} {t : ℝ}
  (hφ : ContinuousAt φ t) {f : E → F} (hf : PhyslibColdAtoms.ClassicalField.PolyBound f) :
  PhyslibColdAtoms.ClassicalField.LocBound t fun s x => φ s • f x
```

Hypotheses:

- `hφ : ContinuousAt φ t`
- `hf : PhyslibColdAtoms.ClassicalField.PolyBound f`

### `PhyslibColdAtoms.ClassicalField.isSolution_of_eigen`

**Explicit solutions from eigenfunctions**: if the motion keeps `A` and `ℒA = -r(A - a)`, then
`h = 1 + αe^{-rt}(A - a)` is a solution.

```lean
theorem PhyslibColdAtoms.ClassicalField.isSolution_of_eigen.{u_2, u_3} {E : Type u_2} {κ : Type u_3}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
  {M : PhyslibColdAtoms.ClassicalField.Dynamics κ E} {U A : E → ℝ}
  (hA : Function.HasTemperateGrowth A) {r a : ℝ}
  (h0 : ∀ (x : E), PhyslibColdAtoms.ClassicalField.along M.stream A x = 0)
  (he : ∀ (x : E), M.drift U A x = -r * (A x - a)) (α : ℝ) :
  PhyslibColdAtoms.ClassicalField.IsSolution M U fun t x => 1 + α * Real.exp (-(r * t)) * (A x - a)
```

Hypotheses:

- `hA : Function.HasTemperateGrowth A`
- `h0 : ∀ (x : E), PhyslibColdAtoms.ClassicalField.along M.stream A x = 0`
- `he : ∀ (x : E), M.drift U A x = -r * (A x - a)`

### `PhyslibColdAtoms.ClassicalField.Modes.energy_ideal`

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.energy_ideal.{u_1, u_2} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {Ω : Type u_2} [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (hg : F.g = 0) :
  F.energy = PhyslibColdAtoms.ClassicalField.idealEnergy fun i => F.ε i - F.μ
```

Hypotheses:

- `hg : F.g = 0`

### `PhyslibColdAtoms.ClassicalField.Modes.ideal_approach`

**Each mode approaches its thermal occupation at the rate `2Gᵢ(εᵢ - μ)`**, whatever the start.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.ideal_approach.{u_1, u_2} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {Ω : Type u_2} [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (hg : F.g = 0) (hμ : ∀ (i : ι), F.μ < F.ε i)
  (hbar : ℝ) {kT : ℝ} (hT : 0 < kT) (G : ι → ℝ) (i : ι) {h : ℝ → (ι → ℂ) → ℝ}
  (hh :
    PhyslibColdAtoms.ClassicalField.IsSolution
      (PhyslibColdAtoms.ClassicalField.growth hbar kT G F.energy) (fun c => kT⁻¹ * F.energy c) h)
  (hm : ∀ (t : ℝ), 0 < t → PhyslibColdAtoms.ClassicalField.thermalMean kT F.energy (h t) = 1)
  {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
  (PhyslibColdAtoms.ClassicalField.thermalMean kT F.energy fun c => ‖c i‖ ^ 2 * h t c) -
      kT / (F.ε i - F.μ) =
    Real.exp (-(2 * G i * (F.ε i - F.μ) * (t - s))) *
      ((PhyslibColdAtoms.ClassicalField.thermalMean kT F.energy fun c => ‖c i‖ ^ 2 * h s c) -
        kT / (F.ε i - F.μ))
```

Hypotheses:

- `hg : F.g = 0`
- `hμ : ∀ (i : ι), F.μ < F.ε i`
- `hT : 0 < kT`
- `hh : PhyslibColdAtoms.ClassicalField.IsSolution (PhyslibColdAtoms.ClassicalField.growth hbar kT G F.energy) (fun c => kT⁻¹ * F.energy c) h`
- `hm : ∀ (t : ℝ), 0 < t → PhyslibColdAtoms.ClassicalField.thermalMean kT F.energy (h t) = 1`
- `hs : 0 < s`
- `ht : 0 < t`

### `PhyslibColdAtoms.ClassicalField.Modes.ideal_solution`

**A solution away from the thermal state**: `h = 1 + αe^{-2Gᵢ(εᵢ - μ)t}(|cᵢ|²/nᵢ - 1)`. For
`0 ≤ α ≤ 1` it is a probability distribution, and mode `i` starts with `(1 + α)nᵢ` atoms.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.ideal_solution.{u_1, u_2} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {Ω : Type u_2} [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (hg : F.g = 0) (hμ : ∀ (i : ι), F.μ < F.ε i)
  (hbar : ℝ) {kT : ℝ} (hT : 0 < kT) {G : ι → ℝ} (hG : ∀ (i : ι), 0 < G i) (i : ι) {α : ℝ}
  (h0 : 0 ≤ α) (h1 : α ≤ 1) :
  have n := kT / (F.ε i - F.μ);
  have h := fun t c => 1 + α / n * Real.exp (-(2 * G i * (F.ε i - F.μ) * t)) * (‖c i‖ ^ 2 - n);
  PhyslibColdAtoms.ClassicalField.IsSolution
      (PhyslibColdAtoms.ClassicalField.growth hbar kT G F.energy) (fun c => kT⁻¹ * F.energy c) h ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ (c : ι → ℂ), 0 ≤ h t c) ∧
      ∀ (t : ℝ), PhyslibColdAtoms.ClassicalField.thermalMean kT F.energy (h t) = 1
```

Hypotheses:

- `hg : F.g = 0`
- `hμ : ∀ (i : ι), F.μ < F.ε i`
- `hT : 0 < kT`
- `hG : ∀ (i : ι), 0 < G i`
- `h0 : 0 ≤ α`
- `h1 : α ≤ 1`

### `PhyslibColdAtoms.ClassicalField.Modes.average_approaches`

**The interacting field reaches its thermal averages exponentially fast.** With damping and noise in
every mode there is one rate `λ > 0` for all initial states and all quantities `A`:
`|⟨A⟩ₜ - ⟨A⟩| ≤ e^{-λ(t - s)} √(⟨A²⟩ ⟨(hₛ - 1)²⟩)`.

```lean
theorem PhyslibColdAtoms.ClassicalField.Modes.average_approaches.{u_1, u_2} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {Ω : Type u_2} [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
  (F : PhyslibColdAtoms.ClassicalField.Modes ν ι) (hF : F.Stable) (hbar : ℝ) {kT : ℝ} (hT : 0 < kT)
  {G : ι → ℝ} (hG : ∀ (i : ι), 0 < G i) :
  ∃ lam > 0,
    ∀ (h : ℝ → (ι → ℂ) → ℝ),
      PhyslibColdAtoms.ClassicalField.IsSolution
          (PhyslibColdAtoms.ClassicalField.growth hbar kT G F.energy) (fun c => kT⁻¹ * F.energy c)
          h →
        (∀ (t : ℝ), 0 < t → PhyslibColdAtoms.ClassicalField.thermalMean kT F.energy (h t) = 1) →
          ∀ (A : (ι → ℂ) → ℝ),
            Continuous A →
              PhyslibColdAtoms.ClassicalField.PolyBound A →
                ∀ (s t : ℝ),
                  0 < s →
                    s ≤ t →
                      |(PhyslibColdAtoms.ClassicalField.thermalMean kT F.energy fun c =>
                              A c * h t c) -
                            PhyslibColdAtoms.ClassicalField.thermalMean kT F.energy A| ≤
                        Real.exp (-(lam * (t - s))) *
                          √((PhyslibColdAtoms.ClassicalField.thermalMean kT F.energy fun c =>
                                A c ^ 2) *
                              PhyslibColdAtoms.ClassicalField.thermalMean kT F.energy fun c =>
                                (h s c - 1) ^ 2)
```

Hypotheses:

- `hF : F.Stable`
- `hT : 0 < kT`
- `hG : ∀ (i : ι), 0 < G i`
