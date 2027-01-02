# The sum of squared phase bounds for a free pair

Module `PhyslibColdAtoms.Mixtures.SquaredPhase`, source [`PhyslibColdAtoms/Mixtures/SquaredPhase.lean`](../../../PhyslibColdAtoms/Mixtures/SquaredPhase.lean).

## Overview

The integrated phase for an energy gap Δ is bounded in norm by t/ħ
and, off resonance, by 2/|Δ|. Count the sites carrying large weights
by the volume of an energy shell. Integrating the counts shows that
the sum of the squared bounds per unit volume in a fixed region grows
at most linearly in time, apart from a term due to lattice spacing.

Far from the incident mode the energy gap grows at least quadratically
in the transfer length. The squared bound then decays at least as fast
as the inverse fourth power. In three dimensions this tail is summable
and its bound per unit volume is independent of time and of the cut-off.

## Key results

* `sum_inv_fourth_tail_le` bounds the exterior sum on the lattice.
* `phaseSquare_le` combines the two estimates for a finite set of transfers.
* `exists_phaseSquare_uniform_le` gives a uniform bound on finite boxes.
* `eventually_phaseSquare_le_of_linear` allows time up to a multiple of L.
* `eventually_phaseSquare_le` bounds the sum divided by volume and time.

## Hypotheses

Use a positive reduced mass and free kinetic energies. The finite estimate
takes a positive lattice spacing h, time t ≥ ħ and a radius Q at least
2h and at least four times the incident wave number. For growing boxes
assume bounded incident wave numbers, t and L tending to infinity and
t eventually bounded by a fixed positive multiple of L. This includes
t²/L tending to zero. No covering or count condition is needed on the
transfer set.

### `PhyslibColdAtoms.BoxSum.sum_inv_fourth_tail_le`

**Inverse fourth powers on the transfer lattice.** For a site of
length at least Q the points of its cell have length at least Q/2 and
at most 3/2 times the length of the site.

```lean
theorem PhyslibColdAtoms.BoxSum.sum_inv_fourth_tail_le {h Q : ℝ} {A : Finset (Fin 3 → ℤ)} (hh : 0 < h)
  (hQ : 2 * h ≤ Q) (hA : ∀ q ∈ A, Q ≤ ‖PhyslibColdAtoms.BoxSum.point h q‖) :
  h ^ 3 * ∑ q ∈ A, 1 / ‖PhyslibColdAtoms.BoxSum.point h q‖ ^ 4 ≤ 81 * Real.pi / (2 * Q)
```

Hypotheses:

- `hh : 0 < h`
- `hQ : 2 * h ≤ Q`
- `hA : ∀ q ∈ A, Q ≤ ‖PhyslibColdAtoms.BoxSum.point h q‖`

### `PhyslibColdAtoms.Mixtures.Contact.phaseSquare_le`

**Finite sum of squared phase bounds.** The radius Q separates
the bounded and exterior regions. The first two terms are independent
of time. The last term accounts for the finite lattice spacing.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phaseSquare_le {μ h t Q : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} (hμ : 0 < μ) (hh : 0 < h) (ht : ↑Constants.ℏ ≤ t)
  (hQ : 2 * h ≤ Q) (hK : 4 * ‖K‖ ≤ Q) (A : Finset (Fin 3 → ℤ)) :
  h ^ 3 *
      ∑ q ∈ A,
        PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) t
            (PhyslibColdAtoms.Mixtures.Contact.transferGap μ K h q) ^
          2 ≤
    128 * Real.pi * (2 * Q) ^ 3 + (8 * μ / ↑Constants.ℏ ^ 2) ^ 2 * (81 * Real.pi / (2 * Q)) +
        8 * (8 * Real.pi * (2 * Q) * (2 * μ / ↑Constants.ℏ ^ 2)) / ↑Constants.ℏ * t +
      4 * (24 * Real.pi * (2 * Q) ^ 2) / ↑Constants.ℏ ^ 2 * h * t ^ 2
```

Hypotheses:

- `hμ : 0 < μ`
- `hh : 0 < h`
- `ht : ↑Constants.ℏ ≤ t`
- `hQ : 2 * h ≤ Q`
- `hK : 4 * ‖K‖ ≤ Q`

### `PhyslibColdAtoms.Mixtures.Contact.exists_phaseSquare_uniform_le`

**Bound per unit volume and time.** When the spacing is at most
one, a single constant works for all times in [ℏ, DL], all incident
wave numbers up to R and all finite sets.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exists_phaseSquare_uniform_le {μ D : ℝ} (hμ : 0 < μ) (R : ℝ)
  (hD : 0 < D) :
  ∃ C,
    0 < C ∧
      ∀ {L t : ℝ} {K : PhyslibColdAtoms.Scattering.Space3},
        0 < L →
          2 * Real.pi / L ≤ 1 →
            ↑Constants.ℏ ≤ t →
              t ≤ D * L →
                ‖K‖ ≤ R →
                  ∀ (A : Finset (Fin 3 → ℤ)),
                    (∑ q ∈ A,
                          PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) t
                              (PhyslibColdAtoms.Mixtures.Contact.transferGap μ K (2 * Real.pi / L)
                                q) ^
                            2) /
                        (L ^ 3 * t) ≤
                      C
```

Hypotheses:

- `hμ : 0 < μ`
- `hD : 0 < D`

### `PhyslibColdAtoms.Mixtures.Contact.eventually_phaseSquare_le_of_linear`

**Uniform bound for times at most linear in the side length.**
The sum divided by volume and time is eventually bounded independently
of the choice and size of the transfer set.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.eventually_phaseSquare_le_of_linear {μ R D : ℝ} {L t : ℕ → ℝ}
  {K : ℕ → PhyslibColdAtoms.Scattering.Space3} (hμ : 0 < μ)
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) (hD : 0 < D)
  (htL : ∀ᶠ (n : ℕ) in Filter.atTop, t n ≤ D * L n) (hK : ∀ᶠ (n : ℕ) in Filter.atTop, ‖K n‖ ≤ R) :
  ∃ C,
    0 < C ∧
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (A : Finset (Fin 3 → ℤ)),
          (∑ q ∈ A,
                PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) (t n)
                    (PhyslibColdAtoms.Mixtures.Contact.transferGap μ (K n) (2 * Real.pi / L n) q) ^
                  2) /
              (L n ^ 3 * t n) ≤
            C
```

Hypotheses:

- `hμ : 0 < μ`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hD : 0 < D`
- `htL : ∀ᶠ (n : ℕ) in Filter.atTop, t n ≤ D * L n`
- `hK : ∀ᶠ (n : ℕ) in Filter.atTop, ‖K n‖ ≤ R`

### `PhyslibColdAtoms.Mixtures.Contact.eventually_phaseSquare_le`

**Uniform bound in the collision limit.** The mesh condition
t²/L → 0 ensures that t is eventually at most L.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.eventually_phaseSquare_le {μ R : ℝ} {L t : ℕ → ℝ}
  {K : ℕ → PhyslibColdAtoms.Scattering.Space3} (hμ : 0 < μ)
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hm : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0))
  (hK : ∀ᶠ (n : ℕ) in Filter.atTop, ‖K n‖ ≤ R) :
  ∃ C,
    0 < C ∧
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (A : Finset (Fin 3 → ℤ)),
          (∑ q ∈ A,
                PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) (t n)
                    (PhyslibColdAtoms.Mixtures.Contact.transferGap μ (K n) (2 * Real.pi / L n) q) ^
                  2) /
              (L n ^ 3 * t n) ≤
            C
```

Hypotheses:

- `hμ : 0 < μ`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hm : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hK : ∀ᶠ (n : ℕ) in Filter.atTop, ‖K n‖ ≤ R`
