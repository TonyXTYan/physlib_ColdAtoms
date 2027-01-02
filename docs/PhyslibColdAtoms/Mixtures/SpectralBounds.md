# Phase sums on a fixed energy interval

Module `PhyslibColdAtoms.Mixtures.SpectralBounds`, source [`PhyslibColdAtoms/Mixtures/SpectralBounds.lean`](../../../PhyslibColdAtoms/Mixtures/SpectralBounds.lean).

## Overview

The radius of the shifted free energy shell stays bounded as long as
the energy shift does. This gives a uniform estimate proportional to
Q + log t for the sum of phase bounds per unit volume. For the part
of the spectrum outside the interval, the sum of squared phase bounds
at a fixed time is bounded per unit volume, uniformly over all finite
sets. In three dimensions the inverse fourth power of the length of a
transfer has a summable tail.

## Key results

* `exists_shiftedPhase_window_le` controls a finite box at times up to L.
* `eventually_shiftedPhase_window_le` bounds all shifts in a fixed interval.
* `eventually_phaseSquare_fixed_le` controls the term from the rest
  of the spectrum.

## Hypotheses

The reduced mass is positive, the incident wave numbers stay bounded
and the side L tends to infinity. The shifted sum uses t, Q → ∞,
t²/L → 0 and a bound on the number of sites divided by (LQ)³.
The squared sum uses a fixed time τ ≥ ℏ and needs no site count.

### `PhyslibColdAtoms.Mixtures.Contact.exists_shiftedPhase_window_le`

**Bound for all shifts in a fixed interval.** The constant is
independent of the box, the time up to L and the cut-off Q.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exists_shiftedPhase_window_le {μ : ℝ} (hμ : 0 < μ) (R D : ℝ)
  {Y : ℝ} (_hY : 0 ≤ Y) :
  ∃ C,
    0 < C ∧
      ∀ {L t Q : ℝ} {K : PhyslibColdAtoms.Scattering.Space3} {A : Finset (Fin 3 → ℤ)},
        0 < L →
          2 * Real.pi / L ≤ 1 →
            1 ≤ t →
              1 ≤ Q →
                t / L ≤ 1 →
                  ‖K‖ ≤ R →
                    ↑A.card / (L * Q) ^ 3 ≤ D →
                      ∀ (y : ℝ),
                        |y| ≤ Y →
                          (∑ q ∈ A,
                                PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound
                                  (↑Constants.ℏ) t
                                  (y -
                                    PhyslibColdAtoms.Mixtures.Contact.transferGap μ K
                                      (2 * Real.pi / L) q)) /
                              L ^ 3 ≤
                            C * (Q + Real.log t)
```

Hypotheses:

- `hμ : 0 < μ`
- `_hY : 0 ≤ Y`

### `PhyslibColdAtoms.Mixtures.Contact.eventually_shiftedPhase_window_le`

**Growing boxes near the incident energy.** The constant may
depend on the chosen half-width Y, independently of the cut-off.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.eventually_shiftedPhase_window_le {μ R D : ℝ} {L t Q : ℕ → ℝ}
  {K : ℕ → PhyslibColdAtoms.Scattering.Space3} {S : ℕ → Finset (Fin 3 → ℤ)} (hμ : 0 < μ)
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
  (hm : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0))
  (hK : ∀ᶠ (n : ℕ) in Filter.atTop, ‖K n‖ ≤ R)
  (hD : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(S n).card / (L n * Q n) ^ 3 ≤ D) {Y : ℝ} (hY : 0 ≤ Y) :
  ∃ C,
    0 < C ∧
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (y : ℝ),
          |y| ≤ Y →
            (∑ q ∈ S n,
                  PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) (t n)
                    (y -
                      PhyslibColdAtoms.Mixtures.Contact.transferGap μ (K n) (2 * Real.pi / L n)
                        q)) /
                L n ^ 3 ≤
              C * (Q n + Real.log (t n))
```

Hypotheses:

- `hμ : 0 < μ`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hm : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hK : ∀ᶠ (n : ℕ) in Filter.atTop, ‖K n‖ ≤ R`
- `hD : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(S n).card / (L n * Q n) ^ 3 ≤ D`
- `hY : 0 ≤ Y`

### `PhyslibColdAtoms.Mixtures.Contact.eventually_phaseSquare_fixed_le`

**Fixed time bound per unit volume.** Uniform over finite sets,
including sets with arbitrarily distant transfers.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.eventually_phaseSquare_fixed_le {μ R τ : ℝ} {L : ℕ → ℝ}
  {K : ℕ → PhyslibColdAtoms.Scattering.Space3} (hμ : 0 < μ)
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop) (hτ : ↑Constants.ℏ ≤ τ)
  (hK : ∀ᶠ (n : ℕ) in Filter.atTop, ‖K n‖ ≤ R) :
  ∃ N,
    0 < N ∧
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (A : Finset (Fin 3 → ℤ)),
          (∑ q ∈ A,
                PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) τ
                    (PhyslibColdAtoms.Mixtures.Contact.transferGap μ (K n) (2 * Real.pi / L n) q) ^
                  2) /
              L n ^ 3 ≤
            N
```

Hypotheses:

- `hμ : 0 < μ`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `hτ : ↑Constants.ℏ ≤ τ`
- `hK : ∀ᶠ (n : ℕ) in Filter.atTop, ‖K n‖ ≤ R`
