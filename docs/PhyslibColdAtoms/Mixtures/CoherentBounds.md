# Growth of the coherent sum in periodic boxes

Module `PhyslibColdAtoms.Mixtures.CoherentBounds`, source [`PhyslibColdAtoms/Mixtures/CoherentBounds.lean`](../../../PhyslibColdAtoms/Mixtures/CoherentBounds.lean).

## Overview

The modes in a fixed cube containing all resonances have a total phase
weight per unit volume bounded by a constant times log t. This follows
by integrating the leading probabilities from log t to t. Outside the
cube the gaps are positive. An inverse-square sum bounds the remaining
weight by a term linear in the cut-off Q.

There is also a lower bound. The real projection of the amplitudes
outside the fixed cube has one sign. The modes of a smaller cube
inside the cut-off already contribute at least a positive constant
times Q, apart from the possible loss in the resonant region. Together
these estimates bound the coherent weight per unit volume between
b Q − C log t and E Q + C log t with b positive.

## Key results

* `coherentWeight_volume_le` uses a finite rate bound on a time interval.
* `eventually_coherentWeight_bounds` gives both sides for growing boxes.

## Hypotheses

One atom of each species has free kinetic energy in a periodic box.
The masses and box scales are positive. For the finite upper estimate
the leading rate at unit reference coupling times the volume is bounded
on [r,t] and the radius R is at least four times the relative wave number.
For the two-sided result let side L, time t and cut-off Q grow with
t²/L tending to zero and a limiting relative speed. Cover all nonzero
transfers through Q and bound the site count including zero per (LQ)³.
No lower bound on the true error is claimed.

### `PhyslibColdAtoms.Mixtures.Contact.coherentWeight_volume_le`

**Finite upper bound.** A bound B on the leading coefficient at
unit reference coupling from time r to time t controls the inner cube.
The bound D on the site count per (LQ)³ controls additional sites.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coherentWeight_volume_le {m₁ m₂ D L t r Q R B : ℝ}
  {S : Finset (Fin 3 → ℤ)} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (hL : 0 < L) (hr : 0 < r) (hrt : r ≤ t)
  (hQ : 0 < Q) (hR : 0 < R) (p i : Fin 3 → ℤ)
  (hK : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R)
  (hD : ↑(insert 0 S).card / (L * Q) ^ 3 ≤ D)
  (hF :
    ∀ s ∈ Set.Icc r t, L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L 1 s p i S ≤ B) :
  have μ := PhyslibColdAtoms.Scattering.reducedMass m₁ m₂;
  have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i;
  PhyslibColdAtoms.Mixtures.Contact.coherentWeight μ K (2 * Real.pi / L) t (insert 0 S) / L ^ 3 ≤
    (R / Real.pi + 3 / L) ^ 3 * (2 * r / ↑Constants.ℏ) +
        8 * ↑Constants.ℏ * ((B + t / (L ^ 3 * ↑Constants.ℏ ^ 2)) * Real.log (t / r)) +
      Q * (8 * μ / ↑Constants.ℏ ^ 2 * (26 * (1 + 2 * Real.pi / (L * Q)) / (2 * Real.pi) ^ 3 + D))
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hr : 0 < r`
- `hrt : r ≤ t`
- `hQ : 0 < Q`
- `hR : 0 < R`
- `hK : 4 * ‖PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ L p i‖ ≤ R`
- `hD : ↑(insert 0 S).card / (L * Q) ^ 3 ≤ D`
- `hF : ∀ s ∈ Set.Icc r t, L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L 1 s p i S ≤ B`

### `PhyslibColdAtoms.Mixtures.Contact.eventually_coherentWeight_bounds`

**Two-sided estimate on the coherent sum per unit volume.** The
constants can be chosen independently of the box. The upper bound is
useful at any relative growth rates of t and Q. The lower bound forces
linear growth in Q when log t / Q tends to zero.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.eventually_coherentWeight_bounds {m₁ m₂ D : ℝ} {L t Q : ℕ → ℝ}
  {v : ℝ} {p i : ℕ → Fin 3 → ℤ} {S : ℕ → Finset (Fin 3 → ℤ)} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : Filter.Tendsto L Filter.atTop Filter.atTop)
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  (hQ : Filter.Tendsto Q Filter.atTop Filter.atTop)
  (hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0))
  (hv :
    Filter.Tendsto
      (fun n =>
        ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n) (p n) -
            PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n) (i n)‖)
      Filter.atTop (nhds v))
  (hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n))
  (hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D) :
  ∃ b C E,
    0 < b ∧
      ∀ᶠ (n : ℕ) in Filter.atTop,
        have K := PhyslibColdAtoms.Mixtures.Contact.relativeVector m₁ m₂ (L n) (p n) (i n);
        have W :=
          PhyslibColdAtoms.Mixtures.Contact.coherentWeight
              (PhyslibColdAtoms.Scattering.reducedMass m₁ m₂) K (2 * Real.pi / L n) (t n)
              (insert 0 (S n)) /
            L n ^ 3;
        b * Q n - C * Real.log (t n) ≤ W ∧ 0 ≤ W ∧ W ≤ C * Real.log (t n) + E * Q n
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : Filter.Tendsto L Filter.atTop Filter.atTop`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hQ : Filter.Tendsto Q Filter.atTop Filter.atTop`
- `hmesh : Filter.Tendsto (fun n => t n ^ 2 / L n) Filter.atTop (nhds 0)`
- `hv : Filter.Tendsto (fun n => ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ (L n) (p n) - PhyslibColdAtoms.Mixtures.Contact.velocity m₂ (L n) (i n)‖) Filter.atTop (nhds v)`
- `hS : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.BoxSum.Covers (2 * Real.pi / L n) (Q n) (S n)`
- `hcount : ∀ᶠ (n : ℕ) in Filter.atTop, ↑(insert 0 (S n)).card / (L n * Q n) ^ 3 ≤ D`
