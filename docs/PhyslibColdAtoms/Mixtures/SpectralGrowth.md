# Choosing time and cut-off for an arbitrary weak coupling sequence

Module `PhyslibColdAtoms.Mixtures.SpectralGrowth`, source [`PhyslibColdAtoms/Mixtures/SpectralGrowth.lean`](../../../PhyslibColdAtoms/Mixtures/SpectralGrowth.lean).

## Overview

Suppose the box side L grows and the real coupling scale ε tends to
zero at an unspecified rate. Grow both the time and the cut-off by
the smaller of the fourth root of L and the inverse square root of
|ε|. The first bound makes t²/L vanish. The second makes εQ and
ε log t vanish. Neither sequence needs to be monotone.

## Key results

* `spectralGrowth_scales` verifies the mesh and coupling conditions.
* `exists_spectral_times_iff` characterises when the two conditions
  can be met by growing times and cut-offs.
* `tendsto_spectral_velocities_growth` gives the exact coefficient
  for the explicit choice with rounded incident velocities.

## Hypotheses

The side L tends to infinity and ε is eventually nonzero. Use positive
time and cut-off factors. For the collision limit the masses are positive
and the scattering length is real. The equivalence concerns the choice
of scales for a sufficient criterion, without asserting necessity for
convergence of the rate itself.

### `PhyslibColdAtoms.Mixtures.Contact.spectralGrowth`

Common factor by which to grow observation time and cut-off.

```lean
def PhyslibColdAtoms.Mixtures.Contact.spectralGrowth (L ε : ℝ) : ℝ
```

Definition:

```lean
noncomputable def spectralGrowth (L ε : ℝ) : ℝ := min (√(√L)) (√|ε|)⁻¹
```

### `PhyslibColdAtoms.Mixtures.Contact.spectralGrowth_scales`

**Explicit scales for any weak coupling sequence.** With r the
common factor, r²/L ≤ 1/√L and |ε| r ≤ √|ε| eventually.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.spectralGrowth_scales {L ε : ℕ → ℝ} {t₀ Q₀ : ℝ}
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop) (hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0)
  (he : Filter.Tendsto ε Filter.atTop (nhds 0)) (ht : 0 < t₀) (hQ : 0 < Q₀) :
  have r := fun n => PhyslibColdAtoms.Mixtures.Contact.spectralGrowth (L n) (ε n);
  have t := fun n => r n * t₀;
  have Q := fun n => r n * Q₀;
  Filter.Tendsto t Filter.atTop Filter.atTop ∧
    Filter.Tendsto Q Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0)
```

Hypotheses:

- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0`
- `he : Filter.Tendsto ε Filter.atTop (nhds 0)`
- `ht : 0 < t₀`
- `hQ : 0 < Q₀`

### `PhyslibColdAtoms.Mixtures.Contact.exists_spectral_times_iff`

**When can one choose the time and cut-off?** For a prescribed
growing side the scalar criterion admits some diverging time and
cut-off precisely for scales ε tending to zero.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exists_spectral_times_iff {L ε : ℕ → ℝ}
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop) (hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0) :
  (∃ t Q,
      Filter.Tendsto t Filter.atTop Filter.atTop ∧
        Filter.Tendsto Q Filter.atTop Filter.atTop ∧
          Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0) ∧
            Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0)) ↔
    Filter.Tendsto ε Filter.atTop (nhds 0)
```

Hypotheses:

- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_spectral_velocities_growth`

**Exact coefficient for arbitrary growing boxes and weak coupling.**
The time and the cut-off share an explicit diverging factor.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_spectral_velocities_growth {L ε : ℕ → ℝ} {t₀ Q₀ m₁ m₂ : ℝ}
  (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : 0 < t₀) (hQ : 0 < Q₀) (v₁ v₂ : PhyslibColdAtoms.Scattering.Space3)
  (hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0) (he : Filter.Tendsto ε Filter.atTop (nhds 0)) :
  have r := fun n => PhyslibColdAtoms.Mixtures.Contact.spectralGrowth (L n) (ε n);
  have t := fun n => r n * t₀;
  have Q := fun n => r n * Q₀;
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
- `ht : 0 < t₀`
- `hQ : 0 < Q₀`
- `hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0`
- `he : Filter.Tendsto ε Filter.atTop (nhds 0)`
