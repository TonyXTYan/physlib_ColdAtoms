# Controlling the weak-coupling error as the system grows

Module `PhyslibColdAtoms.Mixtures.ScaledRemainder`, source [`PhyslibColdAtoms/Mixtures/ScaledRemainder.lean`](../../../PhyslibColdAtoms/Mixtures/ScaledRemainder.lean).

## Overview

An estimate at fixed volume and time need not remain small as the box,
the set of modes and the observation time grow. The interaction norm in
the bound on the first-order approximation may itself grow.

At coupling εg the state error is bounded by ε²δ, where δ is the bound
computed at g. The squared state error contributes at most
B = L³(εδ)²/t to the rate after multiplication by the volume and division
by ε². Interference with the leading term costs at most 2√(FB), where
F is the leading rate times the volume. Along a sequence for which F
converges, it therefore suffices to show that B tends to zero. A single
incoming plane wave admits a state remainder smaller by a factor of √d
than the full norm bound, where d counts the transfers including zero.

## Key results

* `coefficient_error_of_state`, `coefficient_target_of_state` and
  `tendsto_exactRate_of_state` accept any estimate on the state error.
* `coefficient_incoming_error_le`, `coefficient_incoming_target_le` and
  `tendsto_exactRate_of_incomingCost` use the action on the incoming ket.
* `coefficient_error_le` bounds the error by 2√(FB) + B for one finite system.
* `coefficient_target_le` combines this with a bound on the leading error.
* `tendsto_exactRate_of_cost` gives the exact coefficient the same limit as
  the leading coefficient whenever the perturbation cost tends to zero.

## Hypotheses

Each system contains one atom of each species with fixed positive masses.
The contact matrix element is εg/L³ with g fixed. The side length and time
must eventually be positive and ε must eventually be nonzero. The two limits
for the leading coefficient and the perturbation cost are hypotheses.
Convergence of ε to zero alone would give no control over the other factors
in the cost.

### `PhyslibColdAtoms.Mixtures.Contact.perturbationCost`

A state error bounded by ε²δ contributes at most this amount through
its squared norm after scaling the rate by L³/ε².

```lean
def PhyslibColdAtoms.Mixtures.Contact.perturbationCost (L t ε «δ» : ℝ) : ℝ
```

Definition:

```lean
def perturbationCost (L t ε δ : ℝ) : ℝ := L ^ 3 / t * (ε * δ) ^ 2
```

### `PhyslibColdAtoms.Mixtures.Contact.incomingCost_le`

The cost of the incoming ket estimate is at most the cost computed
from the full operator norm for both factors of the interaction.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.incomingCost_le {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (g ε : ℝ)
  (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i S) ≤
    PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S)
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.coefficient_error_of_state`

**From the state to the collision coefficient.** Any upper bound ε²δ
on the error in the state yields an estimate in terms of the leading
coefficient F and the cost B of the squared remainder.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coefficient_error_of_state {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) {«δ» : ℝ}
  (hδ : PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L (ε * g) t p i S ≤ ε ^ 2 * «δ») :
  have F := L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  have B := PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε «δ»;
  |L ^ 3 * (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - F| ≤
    2 * √(F * B) + B
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`
- `hδ : PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L (ε * g) t p i S ≤ ε ^ 2 * «δ»`

### `PhyslibColdAtoms.Mixtures.Contact.coefficient_incoming_error_le`

**Error for one incoming ket.** Interference contributes at most
2√(FB) and the squared error at most B, with the smaller remainder
computed from the action of the interaction on the incident state.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coefficient_incoming_error_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  have F := L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  have B :=
    PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i S);
  |L ^ 3 * (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - F| ≤
    2 * √(F * B) + B
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.coefficient_error_le`

**Error in the collision coefficient.** At nonzero coupling scale ε, the
cost B controls both the interference with the leading outgoing amplitudes
and the squared remainder. The leading coefficient F may vanish.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coefficient_error_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (g : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  have F := L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  have B :=
    PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
      (PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S);
  |L ^ 3 * (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - F| ≤
    2 * √(F * B) + B
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.coefficient_target_of_state`

Use bounds on the state error, the leading discrepancy from a
target A and the cost of the squared remainder.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coefficient_target_of_state {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) {«δ» : ℝ}
  (hδ : PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L (ε * g) t p i S ≤ ε ^ 2 * «δ»)
  {A E B : ℝ}
  (hf : |L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S - A| ≤ E)
  (hb : PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε «δ» ≤ B) :
  |L ^ 3 * (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - A| ≤
    2 * √((A + E) * B) + B + E
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`
- `hδ : PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L (ε * g) t p i S ≤ ε ^ 2 * «δ»`
- `hf : |L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S - A| ≤ E`
- `hb : PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε «δ» ≤ B`

### `PhyslibColdAtoms.Mixtures.Contact.coefficient_incoming_target_le`

Combine a leading error bound E with any upper bound B on the cost
for the incoming plane wave. The resulting bound uses no finite sum.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coefficient_incoming_target_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) {A E B : ℝ}
  (hf : |L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S - A| ≤ E)
  (hb :
    PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
        (PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i S) ≤
      B) :
  |L ^ 3 * (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - A| ≤
    2 * √((A + E) * B) + B + E
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`
- `hf : |L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S - A| ≤ E`
- `hb : PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε (PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i S) ≤ B`

### `PhyslibColdAtoms.Mixtures.Contact.coefficient_target_le`

A bound of E on the leading error against a target A and a bound of B
on the perturbation cost give a bound for the exact coefficient without
evaluating the leading finite sum.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.coefficient_target_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (g : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ))
  {A E B : ℝ}
  (hf : |L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S - A| ≤ E)
  (hb :
    PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε
        (PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S) ≤
      B) :
  |L ^ 3 * (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - A| ≤
    2 * √((A + E) * B) + B + E
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`
- `hf : |L ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S - A| ≤ E`
- `hb : PhyslibColdAtoms.Mixtures.Contact.perturbationCost L t ε (PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S) ≤ B`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_of_state`

**Joint limit from a state error estimate.** If the leading coefficient
converges, any sequence of bounds ε²δ with vanishing perturbation cost
gives the same limit for the scaled exact coefficient.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_of_state {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (g : ℝ) (L t ε : ℕ → ℝ) (p i : ℕ → Fin 3 → ℤ) (S : ℕ → Finset (Fin 3 → ℤ)) {A : ℝ}
  (he : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < t n ∧ ε n ≠ 0)
  (hf :
    Filter.Tendsto
      (fun n =>
        L n ^ 3 *
          PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ (L n) g (t n) (p n) (i n) (S n))
      Filter.atTop (nhds A))
  {«δ» : ℕ → ℝ}
  (hδ :
    ∀ᶠ (n : ℕ) in Filter.atTop,
      PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n)
          (S n) ≤
        ε n ^ 2 * «δ» n)
  (hb :
    Filter.Tendsto
      (fun n => PhyslibColdAtoms.Mixtures.Contact.perturbationCost (L n) (t n) (ε n) («δ» n))
      Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun n =>
      L n ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) (S n) /
          ε n ^ 2))
    Filter.atTop (nhds A)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `he : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < t n ∧ ε n ≠ 0`
- `hf : Filter.Tendsto (fun n => L n ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ (L n) g (t n) (p n) (i n) (S n)) Filter.atTop (nhds A)`
- `hδ : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) (S n) ≤ ε n ^ 2 * «δ» n`
- `hb : Filter.Tendsto (fun n => PhyslibColdAtoms.Mixtures.Contact.perturbationCost (L n) (t n) (ε n) («δ» n)) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_of_incomingCost`

**Transfer of a limit for a single incident ket.** The leading limit
and vanishing cost suffice even when the bound using two operator norms
grows. The incident labels and transfer sets may vary with the system.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_of_incomingCost {m₁ m₂ : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (g : ℝ) (L t ε : ℕ → ℝ) (p i : ℕ → Fin 3 → ℤ) (S : ℕ → Finset (Fin 3 → ℤ)) {A : ℝ}
  (he : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < t n ∧ ε n ≠ 0)
  (hf :
    Filter.Tendsto
      (fun n =>
        L n ^ 3 *
          PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ (L n) g (t n) (p n) (i n) (S n))
      Filter.atTop (nhds A))
  (hb :
    Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Mixtures.Contact.perturbationCost (L n) (t n) (ε n)
          (PhyslibColdAtoms.Mixtures.Contact.incomingRemainder (L n) g (t n) (p n) (i n) (S n)))
      Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun n =>
      L n ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) (S n) /
          ε n ^ 2))
    Filter.atTop (nhds A)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `he : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < t n ∧ ε n ≠ 0`
- `hf : Filter.Tendsto (fun n => L n ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ (L n) g (t n) (p n) (i n) (S n)) Filter.atTop (nhds A)`
- `hb : Filter.Tendsto (fun n => PhyslibColdAtoms.Mixtures.Contact.perturbationCost (L n) (t n) (ε n) (PhyslibColdAtoms.Mixtures.Contact.incomingRemainder (L n) g (t n) (p n) (i n) (S n))) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_of_cost`

**Transfer of a limit along finite systems.** The box, time, incident
labels and transfer set may all vary. If the leading coefficient converges
and the perturbation cost tends to zero, the exact coefficient at coupling
εg has the same limit after division by ε². Only eventual positivity of
side length and time and eventual nonvanishing of ε are required.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.tendsto_exactRate_of_cost {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (g : ℝ) (L t ε : ℕ → ℝ) (p i : ℕ → Fin 3 → ℤ) (S : ℕ → Finset (Fin 3 → ℤ)) {A : ℝ}
  (he : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < t n ∧ ε n ≠ 0)
  (hf :
    Filter.Tendsto
      (fun n =>
        L n ^ 3 *
          PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ (L n) g (t n) (p n) (i n) (S n))
      Filter.atTop (nhds A))
  (hb :
    Filter.Tendsto
      (fun n =>
        PhyslibColdAtoms.Mixtures.Contact.perturbationCost (L n) (t n) (ε n)
          (PhyslibColdAtoms.Mixtures.Contact.pairRemainder (L n) g (t n) (p n) (i n) (S n)))
      Filter.atTop (nhds 0)) :
  Filter.Tendsto
    (fun n =>
      L n ^ 3 *
        (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ (L n) (ε n * g) (t n) (p n) (i n) (S n) /
          ε n ^ 2))
    Filter.atTop (nhds A)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `he : ∀ᶠ (n : ℕ) in Filter.atTop, 0 < L n ∧ 0 < t n ∧ ε n ≠ 0`
- `hf : Filter.Tendsto (fun n => L n ^ 3 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ (L n) g (t n) (p n) (i n) (S n)) Filter.atTop (nhds A)`
- `hb : Filter.Tendsto (fun n => PhyslibColdAtoms.Mixtures.Contact.perturbationCost (L n) (t n) (ε n) (PhyslibColdAtoms.Mixtures.Contact.pairRemainder (L n) g (t n) (p n) (i n) (S n))) Filter.atTop (nhds 0)`
