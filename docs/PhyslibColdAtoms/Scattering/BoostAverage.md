# Averaging the detector law over total momentum

Module `PhyslibColdAtoms.Scattering.BoostAverage`, source [`PhyslibColdAtoms/Scattering/BoostAverage.lean`](../../../PhyslibColdAtoms/Scattering/BoostAverage.lean).

## Overview

The source draws a half total momentum s from a fixed probability law.
The relative packet is the same in each sector. The local pulse settings
do not depend on s. Joint measurability in s and the relative label k
allows a continuous distribution as well as a discrete mixture.

## Key results

* `KickSelection.measurable_boostTable` includes the moving filter
  boundaries and the local transition amplitudes.
* `KickSelection.mixed_law` gives nine nonnegative probabilities that
  sum to one after averaging.
* `KickSelection.mixed_marginals` retains both local marginals.
* `KickSelection.mixed_chsh` identifies the CHSH expectation with the
  average of the sector expectations.

## Hypotheses

The distribution describes a classical mixture of total momenta.
The incident relative weight is nonzero. The geometric overlap
conditions need only hold almost surely.

### `PhyslibColdAtoms.Scattering.KickSelection.measurable_jointWeight`

Joint admission weight is measurable in the unobserved half momentum.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.measurable_jointWeight
  (S : PhyslibColdAtoms.Scattering.KickSelection)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  Measurable fun s => PhyslibColdAtoms.Scattering.pairedWeight (S.joint s) x
```

### `PhyslibColdAtoms.Scattering.KickSelection.measurable_unseen`

Rejection at both stations is measurable in the sector momentum.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.measurable_unseen
  (S : PhyslibColdAtoms.Scattering.KickSelection)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : Measurable fun s => S.unseen s x
```

### `PhyslibColdAtoms.Scattering.KickSelection.measurable_boostTable`

Each full detector cell is measurable in the source momentum.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.measurable_boostTable
  (S : PhyslibColdAtoms.Scattering.KickSelection) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β) (i j : PhyslibQuantumMechanics.Bell.Click) :
  Measurable fun s => S.boostTable s x a b i j
```

### `PhyslibColdAtoms.Scattering.KickSelection.mixedTable`

Average over sectors with the same pulse choices in every sector.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.mixedTable (S : PhyslibColdAtoms.Scattering.KickSelection)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  (i j : PhyslibQuantumMechanics.Bell.Click) : ℝ
```

Definition:

```lean
def mixedTable (i j : Click) : ℝ := ∫ s, S.boostTable s x a b i j ∂ν
```

### `PhyslibColdAtoms.Scattering.KickSelection.integrable_boostTable`

The integral over the source distribution exists for each cell.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.integrable_boostTable
  (S : PhyslibColdAtoms.Scattering.KickSelection) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2)
  (i j : PhyslibQuantumMechanics.Bell.Click) :
  MeasureTheory.Integrable (fun s => S.boostTable s x a b i j) ν
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.mixed_law`

Nonnegativity and normalisation survive averaging over the source.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.mixed_law (S : PhyslibColdAtoms.Scattering.KickSelection)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  (∀ (i j : PhyslibQuantumMechanics.Bell.Click), 0 ≤ S.mixedTable x a b ν i j) ∧
    ∑ i, ∑ j, S.mixedTable x a b ν i j = 1
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.mixed_marginals`

Neither marginal depends on the pulse chosen at the other station.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.mixed_marginals
  (S : PhyslibColdAtoms.Scattering.KickSelection) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  {α β α' β' : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2)
  (a' : PhyslibColdAtoms.Scattering.KickSetting α')
  (b' : PhyslibColdAtoms.Scattering.KickSetting β') (i j : PhyslibQuantumMechanics.Bell.Click) :
  ∑ l, S.mixedTable x a b ν i l = ∑ l, S.mixedTable x a b' ν i l ∧
    ∑ l, S.mixedTable x a b ν l j = ∑ l, S.mixedTable x a' b ν l j
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.integrable_physicalProduct`

A sector correlation is integrable against the common source law.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.integrable_physicalProduct
  (S : PhyslibColdAtoms.Scattering.KickSelection) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  MeasureTheory.Integrable
    (fun s => PhyslibColdAtoms.Scattering.clickProduct (S.boostTable s x a b)) ν
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.mixed_product`

The full correlation is the source average of the sector correlations.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.mixed_product
  (S : PhyslibColdAtoms.Scattering.KickSelection) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  PhyslibColdAtoms.Scattering.clickProduct (S.mixedTable x a b ν) =
    ∫ (s : PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.clickProduct (S.boostTable s x a b) ∂ν
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.mixedCHSH`

Signed CHSH on the single observed table at each setting pair.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.mixedCHSH (S : PhyslibColdAtoms.Scattering.KickSelection)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  (a₀ : PhyslibColdAtoms.Scattering.KickSetting 0)
  (a₁ : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (b₀ : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (b₁ : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) : ℝ
```

Definition:

```lean
def mixedCHSH : ℝ :=
  clickProduct (S.mixedTable x a₀ b₀ ν) + clickProduct (S.mixedTable x a₀ b₁ ν) +
    clickProduct (S.mixedTable x a₁ b₀ ν) - clickProduct (S.mixedTable x a₁ b₁ ν)
```

### `PhyslibColdAtoms.Scattering.KickSelection.integrable_boostCHSH`

The sector CHSH score is integrable against the source law.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.integrable_boostCHSH
  (S : PhyslibColdAtoms.Scattering.KickSelection) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2)
  (a₀ : PhyslibColdAtoms.Scattering.KickSetting 0)
  (a₁ : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (b₀ : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (b₁ : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) :
  MeasureTheory.Integrable (fun s => S.boostCHSH s x a₀ a₁ b₀ b₁) ν
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.mixed_chsh`

The signed CHSH combination commutes with the setting-independent mixture.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.mixed_chsh (S : PhyslibColdAtoms.Scattering.KickSelection)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (ν : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  [MeasureTheory.IsProbabilityMeasure ν]
  (ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s) (hx : 0 < ‖x‖ ^ 2)
  (a₀ : PhyslibColdAtoms.Scattering.KickSetting 0)
  (a₁ : PhyslibColdAtoms.Scattering.KickSetting (Real.pi / 2))
  (b₀ : PhyslibColdAtoms.Scattering.KickSetting (3 * Real.pi / 4))
  (b₁ : PhyslibColdAtoms.Scattering.KickSetting (5 * Real.pi / 4)) :
  S.mixedCHSH x ν a₀ a₁ b₀ b₁ =
    ∫ (s : PhyslibColdAtoms.Scattering.Space3), S.boostCHSH s x a₀ a₁ b₀ b₁ ∂ν
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure ν]`
- `ho : ∀ᵐ (s : PhyslibColdAtoms.Scattering.Space3) ∂ν, S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`
