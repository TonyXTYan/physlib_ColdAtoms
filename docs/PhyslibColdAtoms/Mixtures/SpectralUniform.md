# Uniform convergence of the exact collision rate

Module `PhyslibColdAtoms.Mixtures.SpectralUniform`, source [`PhyslibColdAtoms/Mixtures/SpectralUniform.lean`](../../../PhyslibColdAtoms/Mixtures/SpectralUniform.lean).

## Overview

Consider a range of observation times from r to t. Use the latest
time to control the mesh and coupling errors and the earliest time
to control the finite observation error. This gives a single error
bound for the whole interval. It also holds for every smaller nonzero
coupling scale of either sign, every pair of incident labels below a
speed bound, and all admissible sets of transfers.

The reference coefficient 4πa²v uses the actual relative speed v
of the two incident modes at each size of the box. No convergence
of the incident velocities is necessary.

## Key results

* `tendsto_exactRate_spectral_uniform` gives an eventual error below
  any positive tolerance simultaneously for all these choices.

## Hypotheses

Fix positive masses, a real scattering length, a nonnegative speed
bound and a bound on the site count per (LQ)³. Take L, Q, r and t to
infinity, r ≤ t eventually, t²/L → 0 and ε(Q + log t) → 0. Each set
covers the nonzero transfers through Q and counts the incident mode
once. The actual scale η satisfies 0 < |η| ≤ |ε|.

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_spectral_uniform`

**Uniform golden rule for the exact one-pair evolution.** The
same index works for all times in the stated interval, all allowed
labels and transfer sets and both signs of the coupling.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_spectral_uniform {m₁ m₂ V «δ» : ℝ}
  {L t Q r ε : ℕ → ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ) (hV : 0 ≤ V) (D : ℝ)
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
  (hr : Filter.Tendsto r Filter.atTop Filter.atTop) (hrt : ∀ᶠ (n : ℕ) in Filter.atTop, r n ≤ t n)
  (hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0))
  (hweak : Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0))
  (hδ : 0 < «δ») :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ s ∈ Set.Icc (r n) (t n),
      ∀ {η : ℝ} {p i : Fin 3 → ℤ} {S : Finset (Fin 3 → ℤ)},
        η ≠ 0 →
          |η| ≤ |ε n| →
            ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n) p -
                    PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n) i‖ ≤
                V →
              PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) S →
                ↑(insert 0 S).card / (L n * Q n) ^ 3 ≤ D →
                  |L n ^ 3 *
                          (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ (L n) (η * g) s p i S /
                            η ^ 2) -
                        4 * Real.pi * a ^ 2 *
                          ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n) p -
                              PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n) i‖| <
                    «δ»
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hV : 0 ≤ V`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hr : Filter.Tendsto r Filter.atTop Filter.atTop`
- `hrt : ∀ᶠ (n : ℕ) in Filter.atTop, r n ≤ t n`
- `hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hweak : Filter.Tendsto (fun n => ε n * (Q n + Real.log (t n))) Filter.atTop (nhds 0)`
- `hδ : 0 < «δ»`
