# Weaker coupling conditions for rounded incident velocities

Module `PhyslibColdAtoms.Mixtures.SpectralPowers`, source [`PhyslibColdAtoms/Mixtures/SpectralPowers.lean`](../../../PhyslibColdAtoms/Mixtures/SpectralPowers.lean).

## Overview

Take L, t and Q proportional to n^α, n^β and n^γ. When α > 2β and the
exponents are positive, the bounded energy interval estimate applies
to a coupling scale c/n^k for every k > γ. For t and Q proportional to
n this gives every k > 1. Choosing γ = k/2 admits every k > 0.

With Q = log t, it suffices that ε log t → 0. In particular, at any
growing times consistent with the mesh condition one can take
ε = c/(log t)².

## Key results

* `tendsto_spectral_velocities_rpow` handles independent powers.
* `tendsto_spectral_velocities` supplies a cut-off for every k > 0.
* `tendsto_spectral_velocities_log` takes a logarithmic cut-off.
* `tendsto_spectral_velocities_log_sq` gives a concrete logarithmic scale.

## Hypotheses

The masses and scale factors for the box, time and cut-off are positive.
The scattering length is real, and the two incident velocities are
arbitrary and may agree. Take c nonzero, of either sign, in the explicit
examples. In the logarithmic regime L and t tend to infinity with
t²/L → 0. All exponent restrictions suffice for convergence of the exact
coefficient. Necessity in `spectral_power_weak_iff` refers only to the
scalar condition on ε, Q and t.

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_spectral_velocities_rpow`

**Collision limit for independent powers.** Rounding the two
incident velocities works for real exponents and any scattering length.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_spectral_velocities_rpow {m₁ m₂ α β γ k L₀ t₀ Q₀ c : ℝ}
  (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hα : 2 * β < α) (hβ : 0 < β) (hγ : 0 < γ) (hL : 0 < L₀)
  (ht : 0 < t₀) (hQ : 0 < Q₀) (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) (hc : c ≠ 0)
  (hk : γ < k) :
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
- `hk : γ < k`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_spectral_velocities`

At linear time in a box of side n³L₀, taking γ = k/2 gives a
diverging cut-off for any positive decay exponent k.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_spectral_velocities {m₁ m₂ k L₀ t₀ Q₀ c : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (a : ℝ) (hL : 0 < L₀) (ht : 0 < t₀) (hQ : 0 < Q₀)
  (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) (hc : c ≠ 0) (hk : 0 < k) :
  have L := fun n => ↑n ^ 3 * L₀;
  have t := fun n => ↑n * t₀;
  have Q := fun n => ↑n ^ (k / 2) * Q₀;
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
- `hk : 0 < k`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_spectral_velocities_log`

**Logarithmic cut-off.** An arbitrary eventually nonzero scale
with ε log t → 0 suffices for this choice of Q.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_spectral_velocities_log {m₁ m₂ : ℝ} {L t ε : ℕ → ℝ}
  (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0))
  (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) (hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0)
  (hs : Filter.Tendsto (fun n => ε n * Real.log (t n)) Filter.atTop (nhds 0)) :
  have Q := fun n => Real.log (t n);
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
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0`
- `hs : Filter.Tendsto (fun n => ε n * Real.log (t n)) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_spectral_velocities_log_sq`

At scale c/(log t)² the product ε log t goes to zero even for
time sequences growing more slowly than every positive power of n.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_spectral_velocities_log_sq {m₁ m₂ c : ℝ} {L t : ℕ → ℝ}
  (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0))
  (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3) (hc : c ≠ 0) :
  have Q := fun n => Real.log (t n);
  have ε := fun n => c / Q n ^ 2;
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
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hc : c ≠ 0`
