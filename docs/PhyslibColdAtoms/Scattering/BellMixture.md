# Averaging Bell records over a common source of variation

Module `PhyslibColdAtoms.Scattering.BellMixture`, source [`PhyslibColdAtoms/Scattering/BellMixture.lean`](../../../PhyslibColdAtoms/Scattering/BellMixture.lean).

## Overview

For each of the four setting pairs, average all nine probabilities
over the same distribution. The recorded correlations and CHSH score
average linearly. Common bounds on the CHSH score and the fourth
correlation survive even if an auxiliary bound varies between sectors.

## Key results

* `BellLaw.mixture` gives the averaged table, including all misses.
* `BellLaw.mixture_product` and `BellLaw.mixture_chsh` identify its scores.
* `BellLaw.mixture_bounds` preserves the joint inequalities used for
  the fixed-count product test.

## Hypotheses

The mixing law is a probability measure independent of the settings.
Only the conditional record probabilities need to be measurable up to
null sets. The result describes a single trial. Applying a product test
to repeated records also requires independent draws from the same law.

### `PhyslibColdAtoms.Scattering.BellLaw.mixture`

Average every conditional record probability against the same law.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.mixture.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (Q : Ω → PhyslibColdAtoms.Scattering.BellLaw)
  (hm :
    ∀ (a b : Bool) (i j : PhyslibQuantumMechanics.Bell.Click),
      MeasureTheory.AEStronglyMeasurable (fun w => (Q w).cell a b i j) μ) :
  PhyslibColdAtoms.Scattering.BellLaw
```

Definition:

```lean
def mixture : BellLaw where
  cell a b i j := ∫ w, (Q w).cell a b i j ∂μ
  nonneg a b i j := integral_nonneg fun w => (Q w).nonneg a b i j
  total a b := by
    have hi := integrable_cell μ Q hm a b
    simp only [← integral_finsetSum _ fun j _ => hi _ j]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    simp only [BellLaw.total, integral_const, probReal_univ, one_smul]
```

### `PhyslibColdAtoms.Scattering.BellLaw.mixture_product`

The product correlation is the average of the conditional correlations.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.mixture_product.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (Q : Ω → PhyslibColdAtoms.Scattering.BellLaw)
  (hm :
    ∀ (a b : Bool) (i j : PhyslibQuantumMechanics.Bell.Click),
      MeasureTheory.AEStronglyMeasurable (fun w => (Q w).cell a b i j) μ)
  (a b : Bool) :
  PhyslibColdAtoms.Scattering.clickProduct
      ((PhyslibColdAtoms.Scattering.BellLaw.mixture μ Q hm).cell a b) =
    ∫ (w : Ω), PhyslibColdAtoms.Scattering.clickProduct ((Q w).cell a b) ∂μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hm : ∀ (a b : Bool) (i j : PhyslibQuantumMechanics.Bell.Click), MeasureTheory.AEStronglyMeasurable (fun w => (Q w).cell a b i j) μ`

### `PhyslibColdAtoms.Scattering.BellLaw.mixture_chsh`

The same distribution at all four setting pairs preserves the CHSH average.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.mixture_chsh.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (Q : Ω → PhyslibColdAtoms.Scattering.BellLaw)
  (hm :
    ∀ (a b : Bool) (i j : PhyslibQuantumMechanics.Bell.Click),
      MeasureTheory.AEStronglyMeasurable (fun w => (Q w).cell a b i j) μ) :
  (PhyslibColdAtoms.Scattering.BellLaw.mixture μ Q hm).chsh = ∫ (w : Ω), (Q w).chsh ∂μ
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hm : ∀ (a b : Bool) (i j : PhyslibQuantumMechanics.Bell.Click), MeasureTheory.AEStronglyMeasurable (fun w => (Q w).cell a b i j) μ`

### `PhyslibColdAtoms.Scattering.BellLaw.mixture_bounds`

Common bounds on score and disagreement survive mixing. The auxiliary
number u need not be a measurable choice. The conditional CHSH score
provides a measurable upper bound on u, which relaxes the disagreement
inequality when r is nonnegative.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.mixture_bounds.{u_1} {Ω : Type u_1} [MeasurableSpace Ω]
  (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (Q : Ω → PhyslibColdAtoms.Scattering.BellLaw)
  (hm :
    ∀ (a b : Bool) (i j : PhyslibQuantumMechanics.Bell.Click),
      MeasureTheory.AEStronglyMeasurable (fun w => (Q w).cell a b i j) μ)
  {f z r : ℝ} (hz : 0 < z) (hr : 0 ≤ r)
  (h :
    ∀ᵐ (w : Ω) ∂μ,
      ∃ u,
        f ≤ u ∧
          2 + z * u ≤ (Q w).chsh ∧
            1 - r * u ≤ PhyslibColdAtoms.Scattering.clickProduct ((Q w).cell true true)) :
  ∃ u,
    f ≤ u ∧
      2 + z * u ≤ (PhyslibColdAtoms.Scattering.BellLaw.mixture μ Q hm).chsh ∧
        1 - r * u ≤
          PhyslibColdAtoms.Scattering.clickProduct
            ((PhyslibColdAtoms.Scattering.BellLaw.mixture μ Q hm).cell true true)
```

Hypotheses:

- `[MeasureTheory.IsProbabilityMeasure μ]`
- `hm : ∀ (a b : Bool) (i j : PhyslibQuantumMechanics.Bell.Click), MeasureTheory.AEStronglyMeasurable (fun w => (Q w).cell a b i j) μ`
- `hz : 0 < z`
- `hr : 0 ≤ r`
- `h : ∀ᵐ (w : Ω) ∂μ, ∃ u, f ≤ u ∧ 2 + z * u ≤ (Q w).chsh ∧ 1 - r * u ≤ PhyslibColdAtoms.Scattering.clickProduct ((Q w).cell true true)`
