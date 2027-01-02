# Coupling and cut-off scales for the spectral estimate

Module `PhyslibColdAtoms.Mixtures.SpectralScaling`, source [`PhyslibColdAtoms/Mixtures/SpectralScaling.lean`](../../../PhyslibColdAtoms/Mixtures/SpectralScaling.lean).

## Overview

The weak condition is ε(Q + log t) → 0, where t is the observation
time and Q the cut-off. For the global spectral cost bound one can
impose the additional condition ε²tQ³/L² → 0, where L is the box side.

Suppose side, time and cut-off grow as powers of n with exponents
α, β and γ respectively. With coupling scale c/nᵏ the weak condition
is equivalent to k > γ, and the additional condition amounts to
β + 3γ < 2(α + k). For example, if the side is proportional to n³
and both time and cut-off to n, every k > 1 meets both conditions.

When the time and coupling are prescribed, one can choose a diverging
cut-off satisfying the two conditions exactly when ε log t tends to
zero. Taking Q = log t then suffices. The coupling may change sign.

## Key results

* `spectral_scale_iff` separates the cut-off and logarithmic terms.
* `spectral_of_coherent_scales` compares the earlier sufficient conditions.
* `spectral_power_weak_iff` gives the threshold for weak coupling.
* `spectral_power_scales` gives both conditions for the global cost bound.
* `spectral_log_scales` checks a logarithmically growing cut-off.
* `exists_spectral_weak_iff` and `exists_spectral_scales_iff` eliminate Q.

## Hypotheses

The weak criterion needs only t → ∞ for the choice of Q. To include the
global cost condition take L → ∞ with t²/L tending to zero. For the power
laws assume positive scale factors, α > 2β > 0, γ > 0 and c nonzero.
The equivalences are for the sufficient scalar conditions alone.
They give no necessary conditions on the exact dynamics.

### `PhyslibColdAtoms.Mixtures.Contact.spectral_scale_iff`

Since Q and log t are eventually positive, multiplying their sum by
a possibly signed scale ε tends to zero precisely when multiplying each
term by ε gives a limit of zero.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.spectral_scale_iff {t Q ε : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop) :
  Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => ε n * Q n) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n => ε n * Real.log (t n)) Filter.atTop (nhds 0)
```

Hypotheses:

- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`

### `PhyslibColdAtoms.Mixtures.Contact.spectral_of_coherent_scales`

**Comparison with the coherent estimate.** If the earlier near
and far scales vanish, the weak condition and the additional condition
for the global spectral cost both hold. This compares sufficient
conditions. It does not compare the sizes of the finite bounds.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.spectral_of_coherent_scales {L t Q ε : ℕ → ℝ}
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
  (hnear :
    Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * Real.log (t n) ^ 2) Filter.atTop (nhds 0))
  (hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)) :
  Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 / L n ^ 2) Filter.atTop (nhds 0)
```

Hypotheses:

- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hnear : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * Real.log (t n) ^ 2) Filter.atTop (nhds 0)`
- `hfar : Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Mixtures.Contact.exists_spectral_weak_iff`

A diverging cut-off satisfying the weak condition exists precisely
when ε log t tends to zero. This equivalence does not involve the box.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exists_spectral_weak_iff {t ε : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) :
  (∃ Q,
      Filter.Tendsto Q Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0)) ↔
    Filter.Tendsto (fun n => ε n * Real.log (t n)) Filter.atTop (nhds 0)
```

Hypotheses:

- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`

### `PhyslibColdAtoms.Mixtures.Contact.spectral_power_weak_iff`

**Power-law threshold for the weak condition.** The combined scale
ε(Q + log t) tends to zero exactly when k exceeds the exponent γ
of the cut-off. No further relation between γ and the box exponent
α is needed for this condition.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.spectral_power_weak_iff {α β γ L₀ t₀ Q₀ c : ℝ} (k : ℝ)
  (hα : 2 * β < α) (hβ : 0 < β) (hγ : 0 < γ) (hL : 0 < L₀) (ht : 0 < t₀) (hQ : 0 < Q₀)
  (hc : c ≠ 0) :
  have L := fun n => ↑n ^ α * L₀;
  have t := fun n => ↑n ^ β * t₀;
  have Q := fun n => ↑n ^ γ * Q₀;
  have ε := fun n => c / ↑n ^ k;
  Filter.Tendsto L Filter.atTop Filter.atTop ∧
    Filter.Tendsto t Filter.atTop Filter.atTop ∧
      Filter.Tendsto Q Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0) ∧
          (∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0) ∧
            (Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0) ↔ γ < k)
```

Hypotheses:

- `hα : 2 * β < α`
- `hβ : 0 < β`
- `hγ : 0 < γ`
- `hL : 0 < L₀`
- `ht : 0 < t₀`
- `hQ : 0 < Q₀`
- `hc : c ≠ 0`

### `PhyslibColdAtoms.Mixtures.Contact.spectral_power_scales`

**Power laws for the global cost bound.** The two strict inequalities
are necessary as well as sufficient for decay of the two scalar
quantities. The exponent k may be real and the prefactor c may have
either sign.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.spectral_power_scales {α β γ L₀ t₀ Q₀ c : ℝ} (k : ℝ)
  (hα : 2 * β < α) (hβ : 0 < β) (hγ : 0 < γ) (hL : 0 < L₀) (ht : 0 < t₀) (hQ : 0 < Q₀)
  (hc : c ≠ 0) :
  have L := fun n => ↑n ^ α * L₀;
  have t := fun n => ↑n ^ β * t₀;
  have Q := fun n => ↑n ^ γ * Q₀;
  have ε := fun n => c / ↑n ^ k;
  Filter.Tendsto L Filter.atTop Filter.atTop ∧
    Filter.Tendsto t Filter.atTop Filter.atTop ∧
      Filter.Tendsto Q Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0) ∧
          (∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0) ∧
            (Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0) ∧
                Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 / L n ^ 2) Filter.atTop (nhds 0) ↔
              γ < k ∧ β + 3 * γ < 2 * (α + k))
```

Hypotheses:

- `hα : 2 * β < α`
- `hβ : 0 < β`
- `hγ : 0 < γ`
- `hL : 0 < L₀`
- `ht : 0 < t₀`
- `hQ : 0 < Q₀`
- `hc : c ≠ 0`

### `PhyslibColdAtoms.Mixtures.Contact.spectral_log_scales`

**Logarithmic cut-off.** Taking Q = log t makes the second
quantity the product of (ε log t)² and t log t / L². The mesh
condition controls this last factor since log t ≤ t.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.spectral_log_scales {L t ε : ℕ → ℝ}
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0))
  (hs : Filter.Tendsto (fun n => ε n * Real.log (t n)) Filter.atTop (nhds 0)) :
  have Q := fun n => Real.log (t n);
  Filter.Tendsto Q Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 / L n ^ 2) Filter.atTop (nhds 0)
```

Hypotheses:

- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hs : Filter.Tendsto (fun n => ε n * Real.log (t n)) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Mixtures.Contact.exists_spectral_scales_iff`

There is a diverging cut-off satisfying the two spectral scale
conditions if and only if ε log t tends to zero.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exists_spectral_scales_iff {L t ε : ℕ → ℝ}
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)) :
  (∃ Q,
      Filter.Tendsto Q Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 / L n ^ 2) Filter.atTop (nhds 0)) ↔
    Filter.Tendsto (fun n => ε n * Real.log (t n)) Filter.atTop (nhds 0)
```

Hypotheses:

- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
