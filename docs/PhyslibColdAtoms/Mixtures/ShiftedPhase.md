# Summing phase bounds about a variable energy

Module `PhyslibColdAtoms.Mixtures.ShiftedPhase`, source [`PhyslibColdAtoms/Mixtures/ShiftedPhase.lean`](../../../PhyslibColdAtoms/Mixtures/ShiftedPhase.lean).

## Overview

The energy in an outer time integral may be different from the free
incident energy. For a real shift y, sum the bounds on the integrated
phases with gaps y − Δ, where Δ ranges over free transfer gaps.

For transfers well beyond both the incident wave number and a constant
times √|y|, the free gap dominates the shift. The inverse squares of
the transfer lengths then bound the sum. In the remaining region an
energy interval contains at most a constant times its width plus a
lattice correction. Integrating the counts produces a logarithm of tQ².

For growing boxes the sum per unit volume is bounded by a constant
times Q + log t plus a term proportional to (√(t/Q) + t/L) |y|.
Both coefficients are uniform in the shift y.

## Key results

* `phaseBound_shifted_tail_le` covers the transfers with large positive gap.
* `shiftedPhase_le` gives a finite estimate for each energy shift.
* `eventually_shiftedPhase_le` gives a single constant valid for every shift.

## Hypotheses

The reduced mass is positive and the free energies are kinetic.
For the finite estimate the spacing is positive and at most one and
the observation time t and cut-off scale Q are at least one.
In the limit L, t and Q tend to infinity with t²/L tending to zero,
the incident wave number stays bounded and the number of sites divided
by (LQ)³ stays bounded. Individual sites may be arbitrarily distant.

### `PhyslibColdAtoms.Mixtures.Contact.phaseBound_shifted_tail_le`

**Inverse square bound at a shifted energy.** The lower bound
on the length of the transfer ensures that the free gap is at least
twice the magnitude of the shift.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.phaseBound_shifted_tail_le {μ : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} (hμ : 0 < μ) (h t y : ℝ) {q : Fin 3 → ℤ}
  (hK : 4 * ‖K‖ ≤ ‖PhyslibColdAtoms.BoxSum.point h q‖)
  (hq : 0 < ‖PhyslibColdAtoms.BoxSum.point h q‖)
  (hy : √(8 * μ / ↑Constants.ℏ ^ 2) * √|y| ≤ ‖PhyslibColdAtoms.BoxSum.point h q‖) :
  PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) t
      (y - PhyslibColdAtoms.Mixtures.Contact.transferGap μ K h q) ≤
    16 * μ / ↑Constants.ℏ ^ 2 * (1 / ‖PhyslibColdAtoms.BoxSum.point h q‖ ^ 2)
```

Hypotheses:

- `hμ : 0 < μ`
- `hK : 4 * ‖K‖ ≤ ‖PhyslibColdAtoms.BoxSum.point h q‖`
- `hq : 0 < ‖PhyslibColdAtoms.BoxSum.point h q‖`
- `hy : √(8 * μ / ↑Constants.ℏ ^ 2) * √|y| ≤ ‖PhyslibColdAtoms.BoxSum.point h q‖`

### `PhyslibColdAtoms.Mixtures.Contact.shiftedPhase_le`

**Finite estimate for an arbitrary energy shift.** Sites within the
shifted energy region contribute a logarithmic term and a correction
for finite spacing. All remaining sites contribute a term linear in Q.
Individual sites may lie arbitrarily far beyond Q.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.shiftedPhase_le {μ R D L t Q : ℝ}
  {K : PhyslibColdAtoms.Scattering.Space3} {A : Finset (Fin 3 → ℤ)} (hμ : 0 < μ) (hL : 0 < L)
  (hh : 2 * Real.pi / L ≤ 1) (ht : 1 ≤ t) (hQ : 1 ≤ Q) (hK : ‖K‖ ≤ R)
  (hD : ↑A.card / (L * Q) ^ 3 ≤ D) (y : ℝ) :
  have B := 5 * |R| + 1 + √(8 * μ / ↑Constants.ℏ ^ 2) * √|y|;
  (∑ q ∈ A,
        PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) t
          (y - PhyslibColdAtoms.Mixtures.Contact.transferGap μ K (2 * Real.pi / L) q)) /
      L ^ 3 ≤
    (2 * D / ↑Constants.ℏ + 16 * μ / ↑Constants.ℏ ^ 2 * (52 / (2 * Real.pi) ^ 3 + D)) * Q +
        16 * Real.pi * (2 * μ / ↑Constants.ℏ ^ 2) / (2 * Real.pi) ^ 3 * B * Real.log (t * Q ^ 2) +
      48 * Real.pi / ((2 * Real.pi) ^ 2 * ↑Constants.ℏ) * B ^ 2 * (t / L)
```

Hypotheses:

- `hμ : 0 < μ`
- `hL : 0 < L`
- `hh : 2 * Real.pi / L ≤ 1`
- `ht : 1 ≤ t`
- `hQ : 1 ≤ Q`
- `hK : ‖K‖ ≤ R`
- `hD : ↑A.card / (L * Q) ^ 3 ≤ D`

### `PhyslibColdAtoms.Mixtures.Contact.eventually_shiftedPhase_le`

**Uniform estimate in the shift y.** A fixed site count per (LQ)³
and bounded incident wave numbers suffice. The coefficient of the
constant term grows at most as Q + log t, independently of the largest
retained transfer.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.eventually_shiftedPhase_le {μ R D : ℝ} {L t Q : ℕ → ℝ}
  {K : ℕ → PhyslibColdAtoms.Scattering.Space3} {S : ℕ → Finset (Fin 3 → ℤ)} (hμ : 0 < μ)
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
  (hm : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0))
  (hK : ∀ᶠ (n : ℕ) in Filter.atTop, ‖K n‖ ≤ R)
  (hD : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(S n).card / (L n * Q n) ^ 3 ≤ D) :
  ∃ C,
    0 < C ∧
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∀ (y : ℝ),
          (∑ q ∈ S n,
                PhyslibQuantumMechanics.Dynamics.Transitions.phaseBound (↑Constants.ℏ) (t n)
                  (y -
                    PhyslibColdAtoms.Mixtures.Contact.transferGap μ (K n) (2 * Real.pi / L n) q)) /
              L n ^ 3 ≤
            C * (Q n + Real.log (t n)) + C * (√(t n / Q n) + t n / L n) * |y|
```

Hypotheses:

- `hμ : 0 < μ`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hm : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hK : ∀ᶠ (n : ℕ) in Filter.atTop, ‖K n‖ ≤ R`
- `hD : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(S n).card / (L n * Q n) ^ 3 ≤ D`
