# One potential, different masses

Module `PhyslibColdAtoms.Scattering.MassScaling`, source [`PhyslibColdAtoms/Scattering/MassScaling.lean`](../../../PhyslibColdAtoms/Scattering/MassScaling.lean).

## Overview

Two isotopes of an element interact with a third atom, and with each other, through nearly the same
potential `V(r)`: the electrons do not notice the mass of the nucleus. What enters the radial
equation is `U = 2m_r V/ħ²`, so a change of the reduced mass multiplies `U` by a number and changes
the scattering length. This file says how.

## Key results

* `ShortRange.sub_scatteringLength` : for two potentials with the same core and range,
  `u₁'(R) u₂'(R) (a₂ - a₁) = ∫ (U₂ - U₁) u₁ u₂ dr`, with the zero-energy waves `u₁`, `u₂`.
* `ShortRange.scatteringLength_mono` : a stronger repulsion has a larger scattering length.
* `ShortRange.speciesPotential_massScale` : `S.massScale` is the same potential energy for another
  reduced mass.
* `ShortRange.scatteringLength_massScale_mono` : **for a repulsive potential the scattering length
  grows with the reduced mass**; `hardSphere_massScale` : for hard spheres it does not change.

That `V` is the same for all isotopes is the Born-Oppenheimer approximation, a hypothesis here.

### `PhyslibColdAtoms.Scattering.IsRadialWave.wronskian`

**Two radial waves compared**: `(u₁p₂ - p₁u₂)(b) - (u₁p₂ - p₁u₂)(a) = ∫ₐᵇ (W₂ - W₁) u₁ u₂`.

```lean
theorem PhyslibColdAtoms.Scattering.IsRadialWave.wronskian {W₁ W₂ u₁ p₁ u₂ p₂ : ℝ → ℝ} {M₁ M₂ : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.IsRadialWave W₁ u₁ p₁)
  (h₂ : PhyslibColdAtoms.Scattering.IsRadialWave W₂ u₂ p₂)
  (hW₁ : PhyslibColdAtoms.Scattering.BoundedBy W₁ M₁)
  (hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M₂) (a b : ℝ) :
  u₁ b * p₂ b - p₁ b * u₂ b - (u₁ a * p₂ a - p₁ a * u₂ a) =
    ∫ (s : ℝ) in a..b, (W₂ s - W₁ s) * (u₁ s * u₂ s)
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.IsRadialWave W₁ u₁ p₁`
- `h₂ : PhyslibColdAtoms.Scattering.IsRadialWave W₂ u₂ p₂`
- `hW₁ : PhyslibColdAtoms.Scattering.BoundedBy W₁ M₁`
- `hW₂ : PhyslibColdAtoms.Scattering.BoundedBy W₂ M₂`

### `PhyslibColdAtoms.Scattering.ShortRange.sub_scatteringLength`

**How the scattering length depends on the potential.** For two potentials with the same core
and range, both away from a resonance,
`u₁'(R) u₂'(R) (a₂ - a₁) = ∫ (U₂ - U₁) u₁ u₂ dr` with the zero-energy waves.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.sub_scatteringLength
  (S T : PhyslibColdAtoms.Scattering.ShortRange) (hc : T.core = S.core) (hR : T.range = S.range)
  (hS : S.p 0 S.range ≠ 0) (hT : T.p 0 S.range ≠ 0) :
  S.p 0 S.range * T.p 0 S.range * (T.scatteringLength - S.scatteringLength) =
    ∫ (s : ℝ) in S.core..S.range, (T.U s - S.U s) * (S.u 0 s * T.u 0 s)
```

Hypotheses:

- `hc : T.core = S.core`
- `hR : T.range = S.range`
- `hS : S.p 0 S.range ≠ 0`
- `hT : T.p 0 S.range ≠ 0`

### `PhyslibColdAtoms.Scattering.ShortRange.scatteringLength_mono`

**A stronger repulsion has a larger scattering length.**

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.scatteringLength_mono
  (S T : PhyslibColdAtoms.Scattering.ShortRange) (hc : T.core = S.core) (hR : T.range = S.range)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (hST : ∀ (r : ℝ), S.core ≤ r → S.U r ≤ T.U r) :
  S.scatteringLength ≤ T.scatteringLength
```

Hypotheses:

- `hc : T.core = S.core`
- `hR : T.range = S.range`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hST : ∀ (r : ℝ), S.core ≤ r → S.U r ≤ T.U r`

### `PhyslibColdAtoms.Scattering.ShortRange.massScale`

The potential `U = 2m_r V/ħ²` of a pair with reduced mass `μ`, written for the same potential
energy `V` and the reduced mass `μ'`.

```lean
def PhyslibColdAtoms.Scattering.ShortRange.massScale (S : PhyslibColdAtoms.Scattering.ShortRange)
  (μ μ' : ℝ) : PhyslibColdAtoms.Scattering.ShortRange
```

Definition:

```lean
noncomputable def massScale (μ μ' : ℝ) : ShortRange := S.scale (μ' / μ)
```

### `PhyslibColdAtoms.Scattering.ShortRange.speciesPotential_massScale`

**It is the same potential energy**: `S` for the atoms `m₁`, `m₂` and its rescaled version for
the atoms `m₃`, `m₄` have the same `V(r)`.

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.speciesPotential_massScale
  (S : PhyslibColdAtoms.Scattering.ShortRange) {m₁ m₂ m₃ m₄ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (h₃ : 0 < m₃) (h₄ : 0 < m₄) :
  (S.massScale (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂)
          (PhyslibColdAtoms.Scattering.reducedMass m₃ m₄)).speciesPotential
      m₃ m₄ =
    S.speciesPotential m₁ m₂
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `h₃ : 0 < m₃`
- `h₄ : 0 < m₄`

### `PhyslibColdAtoms.Scattering.ShortRange.scatteringLength_massScale_mono`

**For a repulsive potential the scattering length grows with the reduced mass.**

```lean
theorem PhyslibColdAtoms.Scattering.ShortRange.scatteringLength_massScale_mono
  (S : PhyslibColdAtoms.Scattering.ShortRange) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {μ μ₁ μ₂ : ℝ} (hμ : 0 < μ) (h₁ : 0 ≤ μ₁) (h : μ₁ ≤ μ₂) :
  (S.massScale μ μ₁).scatteringLength ≤ (S.massScale μ μ₂).scatteringLength
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hμ : 0 < μ`
- `h₁ : 0 ≤ μ₁`
- `h : μ₁ ≤ μ₂`

### `PhyslibColdAtoms.Scattering.hardSphere_massScale`

**Hard spheres do not notice the mass**: `a = R` for every reduced mass.

```lean
theorem PhyslibColdAtoms.Scattering.hardSphere_massScale {R : ℝ} (hR : 0 ≤ R) (μ μ' : ℝ) :
  ((PhyslibColdAtoms.Scattering.hardSphere R hR).massScale μ μ').scatteringLength = R
```

Hypotheses:

- `hR : 0 ≤ R`
