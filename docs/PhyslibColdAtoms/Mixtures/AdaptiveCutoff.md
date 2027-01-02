# Choosing a cut-off after the coupling and time

Module `PhyslibColdAtoms.Mixtures.AdaptiveCutoff`, source [`PhyslibColdAtoms/Mixtures/AdaptiveCutoff.lean`](../../../PhyslibColdAtoms/Mixtures/AdaptiveCutoff.lean).

## Overview

Suppose the time t grows and the coupling scale ε has already been
chosen. Put A = ε²t(log t)². A cut-off Q tending to infinity can
satisfy the two sufficient conditions from the coherent estimate
exactly when A tends to zero.

Take the smaller of log t and the reciprocal fourth root of A.
The first choice makes ε²tQ⁵ at most A Q³. The second bounds A Q³
by the fourth root of A. Both choices tend to infinity.

## Key results

* `adaptiveCutoff_scales` verifies the two estimates for this choice.
* `exists_coherent_scales_iff` eliminates Q from the sufficient conditions.
* `tendsto_exactRate_adaptive` gives the collision limit with this cut-off.

## Hypotheses

The time tends to infinity and the real scale ε is eventually nonzero.
The equivalence concerns the two scalar conditions alone. For the
collision limit use a rounded cube, positive masses and free kinetic
energies, with a limiting relative speed, L → ∞ and t²/L → 0.

### `PhyslibColdAtoms.Mixtures.Contact.adaptiveCutoff`

A cut-off determined by the observation time and coupling scale.

```lean
def PhyslibColdAtoms.Mixtures.Contact.adaptiveCutoff (t ε : ℝ) : ℝ
```

Definition:

```lean
noncomputable def adaptiveCutoff (t ε : ℝ) : ℝ :=
  min (log t) (√(√(ε ^ 2 * t * log t ^ 2)))⁻¹
```

### `PhyslibColdAtoms.Mixtures.Contact.adaptiveCutoff_scales`

**Constructing a diverging cut-off.** The bound on small
transfers controls both contributions since Q ≤ log t.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.adaptiveCutoff_scales {t ε : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) (hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0)
  (hs : Filter.Tendsto (fun n => ε n ^ 2 * t n * Real.log (t n) ^ 2) Filter.atTop (nhds 0)) :
  have Q := fun n => PhyslibColdAtoms.Mixtures.Contact.adaptiveCutoff (t n) (ε n);
  Filter.Tendsto Q Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * Real.log (t n) ^ 2) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)
```

Hypotheses:

- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0`
- `hs : Filter.Tendsto (fun n => ε n ^ 2 * t n * Real.log (t n) ^ 2) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Mixtures.Contact.exists_coherent_scales_iff`

The existence of a cut-off satisfying both sufficient conditions
is equivalent to the single scalar condition ε²t(log t)² → 0.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exists_coherent_scales_iff {t ε : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) (hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0) :
  (∃ Q,
      Filter.Tendsto Q Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 3 * Real.log (t n) ^ 2) Filter.atTop
            (nhds 0) ∧
          Filter.Tendsto (fun n => ε n ^ 2 * t n * Q n ^ 5) Filter.atTop (nhds 0)) ↔
    Filter.Tendsto (fun n => ε n ^ 2 * t n * Real.log (t n) ^ 2) Filter.atTop (nhds 0)
```

Hypotheses:

- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_adaptive`

**Golden rule with an adaptive cut-off.** First choose the
coupling and observation time. The rounded cube at the resulting
cut-off gives the collision coefficient for the exact evolution.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_adaptive {t ε : ℕ → ℝ} {m₁ m₂ v : ℝ} {L : ℕ → ℝ}
  {p i : ℕ → Fin 3 → ℤ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (a : ℝ)
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0))
  (hv :
    Filter.Tendsto
      (fun n =>
        ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n) (p n) -
            PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n) (i n)‖)
      Filter.atTop (nhds v))
  (hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0)
  (hs : Filter.Tendsto (fun n => ε n ^ 2 * t n * Real.log (t n) ^ 2) Filter.atTop (nhds 0)) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  Filter.Tendsto
    (fun n =>
      have S :=
        PhyslibColdAtoms.BoxSum.cutoffCube (2 * Real.pi / L n)
          (PhyslibColdAtoms.Mixtures.Contact.adaptiveCutoff (t n) (ε n));
      L n ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) S /
          ε n ^ 2))
    Filter.atTop (nhds (4 * Real.pi * a ^ 2 * v))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hv : Filter.Tendsto (fun n => ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n) (p n) - PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n) (i n)‖) Filter.atTop (nhds v)`
- `hε : ∀ᶠ (n : ℕ) in Filter.atTop, ε n ≠ 0`
- `hs : Filter.Tendsto (fun n => ε n ^ 2 * t n * Real.log (t n) ^ 2) Filter.atTop (nhds 0)`
