# Choosing the time, box and cut-off for prescribed velocities

Module `PhyslibColdAtoms.Mixtures.CoherentPowers`, source [`PhyslibColdAtoms/Mixtures/CoherentPowers.lean`](../../../PhyslibColdAtoms/Mixtures/CoherentPowers.lean).

## Overview

Round two fixed velocities to the nearest plane waves, one for each
species. Let the box side, time and cut-off grow as powers of n with
exponents α, β and γ. For α > 2β and positive β and γ, a coupling
scale c/nᵏ suffices for the collision limit whenever 2k > β + 5γ.

At linear time and cut-off the threshold for the bound is k > 3.
Taking the cut-off proportional to √n gives k > 7/4 instead. For
every k > 1/2 there is a positive cut-off exponent that works at
linear time. In all these cases the limit is the cross section
4πa² times the prescribed relative speed.

## Key results

* `tendsto_coherentCost_power_iff` characterises decay of the coherent cost.
* `tendsto_coherent_velocities_rpow` gives the exact rate for independent powers.
* `tendsto_coherent_velocities` chooses a cut-off exponent for each k > 1/2.

## Hypotheses

Both masses and all three scale factors are positive. The prefactor
c can have either sign and is nonzero. The criterion for the cost
assumes nonzero reference coupling and only concerns this upper bound.
The rate itself allows any real scattering length and equal velocities.

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_coherentCost_power_iff`

**Threshold for the coherent cost.** At and below the threshold
the cost fails to tend to zero. The exact rate could still converge.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_coherentCost_power_iff {m₁ m₂ α β γ L₀ t₀ Q₀ c : ℝ}
  (h₁ : 0 < m₁) (h₂ : 0 < m₂) {g : ℝ} (hg : g ≠ 0) (hα : 2 * β < α) (hβ : 0 < β) (hγ : 0 < γ)
  (hL : 0 < L₀) (ht : 0 < t₀) (hQ : 0 < Q₀) (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3)
  (hc : c ≠ 0) (k : ℝ) :
  have L := fun n => ↑n ^ α * L₀;
  have t := fun n => ↑n ^ β * t₀;
  have Q := fun n => ↑n ^ γ * Q₀;
  have ε := fun n => c / ↑n ^ k;
  Filter.Tendsto
      (fun n =>
        have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L n) (Q n);
        PhyslibColdAtoms.Mixtures.Contact.perturbationCost (L n) (t n) (ε n)
          (PhyslibColdAtoms.Mixtures.Contact.coherentRemainder m₁ m₂ (L n) g (t n)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₁ (L n) v₁)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₂ (L n) v₂) S))
      Filter.atTop (nhds 0) ↔
    β + 5 * γ < 2 * k
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hg : g ≠ 0`
- `hα : 2 * β < α`
- `hβ : 0 < β`
- `hγ : 0 < γ`
- `hL : 0 < L₀`
- `ht : 0 < t₀`
- `hQ : 0 < Q₀`
- `hc : c ≠ 0`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_coherent_velocities_rpow`

**Collision limit for independent powers.** Rounding the two
incident velocities works for real exponents and any scattering length.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_coherent_velocities_rpow {m₁ m₂ α β γ k L₀ t₀ Q₀ c : ℝ}
  (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hα : 2 * β < α) (hβ : 0 < β) (hγ : 0 < γ) (hL : 0 < L₀)
  (ht : 0 < t₀) (hQ : 0 < Q₀) (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) (hc : c ≠ 0)
  (hk : β + 5 * γ < 2 * k) :
  have L := fun n => ↑n ^ α * L₀;
  have t := fun n => ↑n ^ β * t₀;
  have Q := fun n => ↑n ^ γ * Q₀;
  have ε := fun n => c / ↑n ^ k;
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun n =>
      have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L n) (Q n);
      L n ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ (L n) (ε n * g) (t n)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₁ (L n) v₁)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₂ (L n) v₂) S /
          ε n ^ 2))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2 * ‖v₁ - v₂‖))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hα : 2 * β < α`
- `hβ : 0 < β`
- `hγ : 0 < γ`
- `hL : 0 < L₀`
- `ht : 0 < t₀`
- `hQ : 0 < Q₀`
- `hc : c ≠ 0`
- `hk : β + 5 * γ < 2 * k`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_coherent_velocities`

At linear time in a box of side n³L₀, choose γ halfway between
zero and (2k − 1)/5. The cut-off still diverges for every k > 1/2.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_coherent_velocities {m₁ m₂ k L₀ t₀ Q₀ c : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hL : 0 < L₀) (ht : 0 < t₀) (hQ : 0 < Q₀)
  (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) (hc : c ≠ 0) (hk : 1 / 2 < k) :
  have L := fun n => ↑n ^ 3 * L₀;
  have t := fun n => ↑n * t₀;
  have Q := fun n => ↑n ^ ((2 * k - 1) / 10) * Q₀;
  have ε := fun n => c / ↑n ^ k;
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun n =>
      have S := PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L n) (Q n);
      L n ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ (L n) (ε n * g) (t n)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₁ (L n) v₁)
            (PhyslibColdAtoms.Mixtures.Contact.velocityLabel m₂ (L n) v₂) S /
          ε n ^ 2))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2 * ‖v₁ - v₂‖))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L₀`
- `ht : 0 < t₀`
- `hQ : 0 < Q₀`
- `hc : c ≠ 0`
- `hk : 1 / 2 < k`
