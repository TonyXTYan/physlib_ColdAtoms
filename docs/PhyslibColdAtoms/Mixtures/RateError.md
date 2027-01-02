# Error in the collision rate at finite coupling and time

Module `PhyslibColdAtoms.Mixtures.RateError`, source [`PhyslibColdAtoms/Mixtures/RateError.lean`](../../../PhyslibColdAtoms/Mixtures/RateError.lean).

## Overview

For one distinguishable pair in a periodic cube, sum the exact probabilities of
leaving the incident pair for the allowed transfer channels and divide by time.
Compare this rate with the sum obtained by keeping only the first Dyson correction.

The outgoing kets are orthogonal. Projecting the state error onto all of them
at once costs at most its norm, by Bessel's inequality. This avoids adding a
separate error bound for every transfer. The interaction norm itself can grow
as the set of modes increases. With d transfer labels including zero, the
incoming plane wave reduces one factor of ‖V‖ to ‖V‖/√d. The error estimate
therefore uses a state remainder smaller by a factor of √d.

## Key results

* `pairStateError` measures the error in the full interaction-picture state.
* `exactRate_error_of_state` and `scaled_exactRate_error_of_state` take
  any upper bound on this error.
* `exactRate_incoming_error_le` and `scaled_exactRate_incoming_error_le`
  use the smaller remainder δ/√d for a single incoming ket.
* `exactRate_error_le` bounds the difference from the leading finite sum F by
  δ(2√(tF) + δ)/t, where δ = (t‖V‖/ħ)²/2 on the one-pair sector.
* `scaled_exactRate_error_le` bounds the error after dividing the exact rate
  at coupling εg by ε². At fixed time and cut-off it vanishes at least linearly
  in |ε|.
* `relative_rate_error_le` and `exchange_error_interval` give a relative
  tolerance and a nonzero interval of couplings for a resonant exchange.
* `goldenRule_discrepancy_le` and `goldenRule_error_le` compare the result
  with the continuum collision coefficient 4πa² times the relative speed.

## Hypotheses

The masses, side length and observation time are positive. The model uses
diagonal free kinetic energies and only a real mixed contact interaction.
The scaled statements take ε ≠ 0. For the continuum comparison take the
reference coupling g = 2πħ²a/μ. The finite sum can differ substantially from
the continuum value. The bounds retain this discrepancy explicitly.

### `PhyslibColdAtoms.Mixtures.Contact.pairRemainder_scale`

The bound on the state error is quadratic in the strength of the interaction.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.pairRemainder_scale (L g t ε : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.pairRemainder L (ε * g) t p i S =
    ε ^ 2 * PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S
```

### `PhyslibColdAtoms.Mixtures.Contact.incomingRemainder`

The state remainder bound for one incident pair. Inserting zero counts
the incident mode exactly once, even when it is already in the set.

```lean
def PhyslibColdAtoms.Mixtures.Contact.incomingRemainder (L g t : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) : ℝ
```

Definition:

```lean
def incomingRemainder (L g t : ℝ) (p i : Fin 3 → ℤ)
    (S : Finset (Fin 3 → ℤ)) : ℝ :=
  pairRemainder L g t p i S / √((insert (0 : Fin 3 → ℤ) S).card : ℝ)
```

### `PhyslibColdAtoms.Mixtures.Contact.incomingRemainder_scale`

Scaling the interaction by ε multiplies the remainder bound by ε².

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.incomingRemainder_scale (L g t ε : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L (ε * g) t p i S =
    ε ^ 2 * PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i S
```

### `PhyslibColdAtoms.Mixtures.Contact.incomingRemainder_le`

The incident mode always contributes one label. The estimate using
the incoming ket can therefore only improve the full norm estimate.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.incomingRemainder_le (L g t : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i S ≤
    PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S
```

### `PhyslibColdAtoms.Mixtures.Contact.pairStateError`

Norm of the difference between the exact interaction-picture state
and its first Dyson approximation, before projecting out the incident
pair. The transfer labels include the origin exactly once.

```lean
def PhyslibColdAtoms.Mixtures.Contact.pairStateError (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) : ℝ
```

Definition:

```lean
def pairStateError (m₁ m₂ L g t : ℝ) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) : ℝ :=
  let A := insert (0 : Fin 3 → ℤ) S
  let P := fun j => p + labelAt S j
  let K := fun j => i - labelAt S j
  let a := A.equivFin ⟨0, Finset.mem_insert_self ..⟩
  let n : Label (Fin A.card) (Fin A.card) := ({a}, Finsupp.single a 1)
  let εB := fun j => boxEnergy m₁ L (P j)
  let εF := fun j => boxEnergy m₂ L (K j)
  let H₀ := (free εB εF).onSector (∑ j, n.2 j) n.1.card
  let V := (interaction P K g (L ^ 3)).onSector (∑ j, n.2 j) n.1.card
  let x := incoming n
  ‖Transitions.interaction ℏ H₀ V x t - (x + Dyson.term ℏ (heisenberg ℏ H₀ V) x 1 t)‖
```

### `PhyslibColdAtoms.Mixtures.Contact.exactRate_error_of_state`

**Rate error from any state estimate.** The total probability in
all outgoing channels is a squared norm. Bessel's inequality bounds its
error using a single state estimate, without a channel-count factor.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exactRate_error_of_state {t : ℝ} (m₁ m₂ L g : ℝ) (ht : 0 < t)
  (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) {«δ» : ℝ}
  (hδ : PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L g t p i S ≤ «δ») :
  have F := PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  |PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L g t p i S - F| ≤
    «δ» * (2 * √(t * F) + «δ») / t
```

Hypotheses:

- `ht : 0 < t`
- `hδ : PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L g t p i S ≤ «δ»`

### `PhyslibColdAtoms.Mixtures.Contact.pairStateError_le_incoming`

Use the action on the incident ket once in the first-order remainder.
This estimate does not require resolving the free energy gaps.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.pairStateError_le_incoming {L t : ℝ} (m₁ m₂ : ℝ) (hL : 0 < L)
  (g : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L g t p i S ≤
    PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i S
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.exactRate_incoming_error_le`

**Error for a single incoming plane wave.** Applying the perturbation
to the initial ket saves a factor of √d in the state remainder. Orthogonal
projection controls the sum over all outgoing channels at once.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exactRate_incoming_error_le {L t : ℝ} (m₁ m₂ : ℝ) (hL : 0 < L)
  (g : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  have «δ» := PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i S;
  have F := PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  |PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L g t p i S - F| ≤
    «δ» * (2 * √(t * F) + «δ») / t
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.exactRate_error_le`

**Error in the total finite-box rate.** All outgoing kets are orthogonal.
One bound on the state error therefore controls the entire sum, with no extra
factor counting final modes. The operator norm can depend on the cut-off.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exactRate_error_le {L t : ℝ} (m₁ m₂ : ℝ) (hL : 0 < L) (g : ℝ)
  (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  have «δ» := PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S;
  have F := PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  |PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L g t p i S - F| ≤
    «δ» * (2 * √(t * F) + «δ») / t
```

Hypotheses:

- `hL : 0 < L`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.finiteRate_scale`

Rescaling the contact coupling by any real factor multiplies the leading
rate for a finite set of transfers by the square of that factor.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.finiteRate_scale {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (g ε : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L (ε * g) t p i S =
    ε ^ 2 * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.finiteRate_nonneg`

The leading rate at positive time is nonnegative for every finite set of
transfers, including the empty set.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.finiteRate_nonneg {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (g : ℝ) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ)) :
  0 ≤ PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.scaledRateError`

Bound on the error in the rate divided by ε² for the interaction εg.
Here F and δ are computed at the reference coupling g.

```lean
def PhyslibColdAtoms.Mixtures.Contact.scaledRateError (ε t F «δ» : ℝ) : ℝ
```

Definition:

```lean
def scaledRateError (ε t F δ : ℝ) : ℝ :=
  δ * (2 * |ε| * √(t * F) + ε ^ 2 * δ) / t
```

### `PhyslibColdAtoms.Mixtures.Contact.scaled_exactRate_error_of_state`

An estimate ε²δ for the error in the state at coupling εg yields
a bound on the scaled rate at any nonzero ε.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.scaled_exactRate_error_of_state {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) {«δ» : ℝ}
  (hδ : PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L (ε * g) t p i S ≤ ε ^ 2 * «δ») :
  have F := PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  |PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2 - F| ≤
    PhyslibColdAtoms.Mixtures.Contact.scaledRateError ε t F «δ»
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`
- `hδ : PhyslibColdAtoms.Mixtures.Contact.pairStateError m₁ m₂ L (ε * g) t p i S ≤ ε ^ 2 * «δ»`

### `PhyslibColdAtoms.Mixtures.Contact.scaled_exactRate_incoming_error_le`

The rate bound at coupling εg divided by ε², using the incoming ket
to evaluate one of the two factors of the interaction.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.scaled_exactRate_incoming_error_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  have F := PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  |PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2 - F| ≤
    PhyslibColdAtoms.Mixtures.Contact.scaledRateError ε t F
      (PhyslibColdAtoms.Mixtures.Contact.incomingRemainder L g t p i S)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.scaled_exactRate_error_le`

**Quantitative weak coupling.** For fixed modes, box and time the error
in the scaled exact rate is at most a linear plus a quadratic term in |ε|.
Both signs of the coupling are allowed.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.scaled_exactRate_error_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (g : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  have F := PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  |PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2 - F| ≤
    PhyslibColdAtoms.Mixtures.Contact.scaledRateError ε t F
      (PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.relative_rate_error_le`

**Relative tolerance.** If the scaled state error is at most r times
the norm of the leading outgoing amplitudes, the rate differs by at most
the fraction r(2+r) of the leading rate. This form also covers a dark channel.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.relative_rate_error_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (g : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ) (S : Finset (Fin 3 → ℤ))
  {r : ℝ} (hr : 0 ≤ r)
  (hsmall :
    |ε| * PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S ≤
      r * √(t * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S)) :
  have F := PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  |PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2 - F| ≤
    r * (2 + r) * F
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`
- `hr : 0 ≤ r`
- `hsmall : |ε| * PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S ≤ r * √(t * PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S)`

## Comparison with the continuum coefficient

### `PhyslibColdAtoms.Mixtures.Contact.goldenRule_discrepancy_le`

**Finite-box error against the golden rule.** At coupling εg the exact rate
is divided by ε² and multiplied by the volume. Its absolute discrepancy from
4πa² times the incident relative speed differs from the corresponding
finite-sum discrepancy by at most the volume times the perturbation bound.
This controls both overestimation and underestimation of that discrepancy.
The finite sum can be evaluated by `finiteRate_eq`.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.goldenRule_discrepancy_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁)
  (h₂ : 0 < m₂) (hL : 0 < L) (a : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  have F := PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  have K :=
    4 * Real.pi * a ^ 2 *
      ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
          PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖;
  have R := PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2;
  ||L ^ 3 * R - K| - |L ^ 3 * F - K|| ≤
    L ^ 3 *
      PhyslibColdAtoms.Mixtures.Contact.scaledRateError ε t F
        (PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S)
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.goldenRule_error_le`

**Absolute error budget.** The first term uses the norm of the contact
interaction on the finite sector. The second uses only the explicit sum of
squared sinc terms and the golden-rule value. No smallness of this second term
is assumed.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.goldenRule_error_le {m₁ m₂ L t : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂)
  (hL : 0 < L) (a : ℝ) {ε : ℝ} (hε : ε ≠ 0) (ht : 0 < t) (p i : Fin 3 → ℤ)
  (S : Finset (Fin 3 → ℤ)) :
  have g := PhyslibColdAtoms.Scattering.speciesCoupling m₁ m₂ a;
  have F := PhyslibColdAtoms.Mixtures.Contact.finiteRate m₁ m₂ L g t p i S;
  have K :=
    4 * Real.pi * a ^ 2 *
      ‖PhyslibColdAtoms.Mixtures.Contact.velocity m₁ L p -
          PhyslibColdAtoms.Mixtures.Contact.velocity m₂ L i‖;
  |L ^ 3 * (PhyslibColdAtoms.Mixtures.Contact.exactRate m₁ m₂ L (ε * g) t p i S / ε ^ 2) - K| ≤
    L ^ 3 *
        PhyslibColdAtoms.Mixtures.Contact.scaledRateError ε t F
          (PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p i S) +
      |L ^ 3 * F - K|
```

Hypotheses:

- `h₁ : 0 < m₁`
- `h₂ : 0 < m₂`
- `hL : 0 < L`
- `hε : ε ≠ 0`
- `ht : 0 < t`

### `PhyslibColdAtoms.Mixtures.Contact.exchange_error_interval`

**Resonant exchange at weak coupling.** For a resonant exchange of momenta p
and zero by distinguishable atoms of equal mass, an explicit positive radius
gives a relative error at most 2.01% for every nonzero ε within that radius.
The leading rate here is the finite-time exchange rate.

```lean
theorem PhyslibColdAtoms.Mixtures.Contact.exchange_error_interval {L t m : ℝ} (hm : 0 < m) (hL : 0 < L)
  {g : ℝ} (hg : g ≠ 0) (ht : 0 < t) {p : Fin 3 → ℤ} (hp : p ≠ 0) :
  have F := (g / L ^ 3) ^ 2 * t / ↑Constants.ℏ ^ 2;
  have «δ» := PhyslibColdAtoms.Mixtures.Contact.pairRemainder L g t p 0 {-p};
  have radius := √(t * F) / (100 * (1 + «δ»));
  0 < radius ∧
    ∀ (ε : ℝ),
      ε ≠ 0 →
        |ε| ≤ radius →
          |PhyslibColdAtoms.Mixtures.Contact.exactRate m m L (ε * g) t p 0 {-p} / ε ^ 2 - F| ≤
            201 / 10000 * F
```

Hypotheses:

- `hm : 0 < m`
- `hL : 0 < L`
- `hg : g ≠ 0`
- `ht : 0 < t`
- `hp : p ≠ 0`
