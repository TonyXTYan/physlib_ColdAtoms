# Computing the sign test from aggregated records

Module `PhyslibColdAtoms.Scattering.SignTable`, source [`PhyslibColdAtoms/Scattering/SignTable.lean`](../../../PhyslibColdAtoms/Scattering/SignTable.lean).

## Overview

Keep one integer tally for each of the four setting pairs and nine
outcomes. On either arm only port 1 is negative. The other port and a
miss are positive. A disagreement adds to M and, at the fourth setting,
also to K. The calculation uses only the 36 tallies and the prespecified
incident count. It returns no decision if the totals disagree.

## Key results

* `BellLaw.tableDecision` checks the total and makes the decision using
  integer arithmetic.
* `BellLaw.tableDecision_records` proves agreement with the sign test
  on the original sequence, for every possible sequence.
* `BellLaw.tableReject_eq` gives equality of the two rejection events.

## Hypotheses

Group the records by both settings and both outcomes without dropping
any trials. Rejections and missed detections have the same positive
score. Equivalence is deterministic. Error guarantees still require the
fixed-count sampling hypotheses of the sign test.

### `PhyslibColdAtoms.Scattering.BellLaw.disagrees`

Exactly one detector reports the negative port.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.disagrees (s : PhyslibColdAtoms.Scattering.BellLaw.Shot) : Bool
```

Definition:

```lean
def disagrees (s : Shot) : Bool := (s.2.2.1 == some 1) != (s.2.2.2 == some 1)
```

### `PhyslibColdAtoms.Scattering.BellLaw.gains`

A disagreement on the fourth setting pair gives a positive change.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.gains (s : PhyslibColdAtoms.Scattering.BellLaw.Shot) : Bool
```

Definition:

```lean
def gains (s : Shot) : Bool := s.1 && s.2.1 && disagrees s
```

### `PhyslibColdAtoms.Scattering.BellLaw.tally`

Add the integer tallies in the bins selected by a predicate.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.tally (H : PhyslibColdAtoms.Scattering.BellLaw.Shot → ℕ)
  (b : PhyslibColdAtoms.Scattering.BellLaw.Shot → Bool) : ℕ
```

Definition:

```lean
def tally (H : Shot → ℕ) (b : Shot → Bool) : ℕ := ∑ s, if b s then H s else 0
```

### `PhyslibColdAtoms.Scattering.BellLaw.tableDecision`

Given the prespecified number of trials, return the decision or
`none` for a mismatch in the total. True means reject the local null.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.tableDecision (n : ℕ)
  (H : PhyslibColdAtoms.Scattering.BellLaw.Shot → ℕ) : Option Bool
```

Definition:

```lean
def tableDecision (n : ℕ) (H : Shot → ℕ) : Option Bool :=
  if (∑ s, H s) = n then some (signDecision (tally H disagrees) (tally H gains)) else none
```

### `PhyslibColdAtoms.Scattering.BellLaw.histogram`

Histogram of the full setting and outcome records.

```lean
def PhyslibColdAtoms.Scattering.BellLaw.histogram {n : ℕ}
  (r : Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot)
  (s : PhyslibColdAtoms.Scattering.BellLaw.Shot) : ℕ
```

Definition:

```lean
def histogram {n : ℕ} (r : Fin n → Shot) (s : Shot) : ℕ := by
  classical
  exact ∑ i, if r i = s then 1 else 0
```

### `PhyslibColdAtoms.Scattering.BellLaw.histogram_total`

Grouping every record once preserves the incident count.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.histogram_total {n : ℕ}
  (r : Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot) :
  ∑ s, PhyslibColdAtoms.Scattering.BellLaw.histogram r s = n
```

### `PhyslibColdAtoms.Scattering.BellLaw.tally_counts`

The selected tallies are exactly the two counts in the conditional law.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.tally_counts {n : ℕ}
  (r : Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot) :
  PhyslibColdAtoms.Scattering.BellLaw.tally (PhyslibColdAtoms.Scattering.BellLaw.histogram r)
        PhyslibColdAtoms.Scattering.BellLaw.disagrees =
      PhyslibColdAtoms.Scattering.BellLaw.activeCount r ∧
    PhyslibColdAtoms.Scattering.BellLaw.tally (PhyslibColdAtoms.Scattering.BellLaw.histogram r)
        PhyslibColdAtoms.Scattering.BellLaw.gains =
      PhyslibColdAtoms.Scattering.BellLaw.plusCount r
```

### `PhyslibColdAtoms.Scattering.BellLaw.tableDecision_records`

Reading the histogram gives the same result as scanning the run.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.tableDecision_records {n : ℕ}
  (r : Fin n → PhyslibColdAtoms.Scattering.BellLaw.Shot) :
  PhyslibColdAtoms.Scattering.BellLaw.tableDecision n
        (PhyslibColdAtoms.Scattering.BellLaw.histogram r) =
      some true ↔
    r ∈ PhyslibColdAtoms.Scattering.BellLaw.signReject n
```

### `PhyslibColdAtoms.Scattering.BellLaw.tableDecision_none`

The histogram interface refuses precisely the wrong total.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.tableDecision_none (n : ℕ)
  (H : PhyslibColdAtoms.Scattering.BellLaw.Shot → ℕ) :
  PhyslibColdAtoms.Scattering.BellLaw.tableDecision n H = none ↔ ∑ s, H s ≠ n
```

### `PhyslibColdAtoms.Scattering.BellLaw.tableReject_eq`

Equality of events transfers the error bounds to the integer
calculation on the 36 totals under any trial law.

```lean
theorem PhyslibColdAtoms.Scattering.BellLaw.tableReject_eq (n : ℕ) :
  {r |
      PhyslibColdAtoms.Scattering.BellLaw.tableDecision n
          (PhyslibColdAtoms.Scattering.BellLaw.histogram r) =
        some true} =
    PhyslibColdAtoms.Scattering.BellLaw.signReject n
```
