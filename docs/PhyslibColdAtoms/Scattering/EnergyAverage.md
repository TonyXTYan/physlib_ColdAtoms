# Many energies at late times

Module `PhyslibColdAtoms.Scattering.EnergyAverage`, source [`PhyslibColdAtoms/Scattering/EnergyAverage.lean`](../../../PhyslibColdAtoms/Scattering/EnergyAverage.lean).

## Overview

The Riemann-Lebesgue lemma for energies: the phases `e^{-ic|K|²t}` of the kinetic energies average any
integrable function of the wave vector to zero at late times, and at early ones.

## Key results

* `tendsto_integral_energy` : `∫ F(K) e^{-ic|K|²t} dK → 0` as `|t| → ∞`.

## Hypotheses

Only that `F` is integrable.

### `PhyslibColdAtoms.Scattering.energyPhase`

The phase of the kinetic energy `ħc|K|²` after the time `t`.

```lean
def PhyslibColdAtoms.Scattering.energyPhase (c t k : ℝ) : ℂ
```

Definition:

```lean
noncomputable def energyPhase (c t k : ℝ) : ℂ := Complex.exp (-(Complex.I * (c * k ^ 2 * t : ℝ)))
```

### `PhyslibColdAtoms.Scattering.norm_energyPhase`

```lean
theorem PhyslibColdAtoms.Scattering.norm_energyPhase (c t k : ℝ) :
  ‖PhyslibColdAtoms.Scattering.energyPhase c t k‖ = 1
```

### `PhyslibColdAtoms.Scattering.continuous_energyPhase`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_energyPhase (c t : ℝ) :
  Continuous (PhyslibColdAtoms.Scattering.energyPhase c t)
```

### `PhyslibColdAtoms.Scattering.tendsto_integral_energy`

**The Riemann-Lebesgue lemma for energies.**

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_integral_energy {F : PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (hF : MeasureTheory.Integrable F MeasureTheory.volume) {c : ℝ} (hc : c ≠ 0) :
  Filter.Tendsto
    (fun t =>
      ∫ (K : PhyslibColdAtoms.Scattering.Space3),
        PhyslibColdAtoms.Scattering.energyPhase c t ‖K‖ * F K)
    (Filter.cocompact ℝ) (nhds 0)
```

Hypotheses:

- `hF : MeasureTheory.Integrable F MeasureTheory.volume`
- `hc : c ≠ 0`
