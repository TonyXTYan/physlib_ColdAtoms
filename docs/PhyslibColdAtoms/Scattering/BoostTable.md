# A detector table with two local filters

Module `PhyslibColdAtoms.Scattering.BoostTable`, source [`PhyslibColdAtoms/Scattering/BoostTable.lean`](../../../PhyslibColdAtoms/Scattering/BoostTable.lean).

## Overview

Partition the incident pairs according to which stations accept.
If one atom passes alone, only its own pulse can influence the recorded
event. If neither passes, record two misses. Add the four contributions
to each cell before dividing by the full incident weight.

## Key results

* `KickSelection.boost_law` proves normalisation and positivity.
* `KickSelection.boost_left` and `KickSelection.boost_right` give the
  two local marginals, including the one-sided trials.
* `KickSelection.boost_product` computes the all-pair correlation.
* `KickSelection.boost_zero` recovers the original table cell by cell.

## Hypotheses

The relative wavefunction is common to the two branches, with
nonzero incident weight. The geometry keeps all accepted labels
inside one transverse ball. The filters preserve coherence within
each ladder and are fixed independently of the settings.

### `PhyslibColdAtoms.Scattering.KickSelection.seen`

A pair contributes to this weight if either station admits it.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.seen (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℝ
```

Definition:

```lean
def seen : ℝ := pairedWeight (S.joint s) x + S.singleWeight s x
```

### `PhyslibColdAtoms.Scattering.KickSelection.unseen`

All momenta rejected by both stations, including the complement
of the two transverse balls.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.unseen (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : ℝ
```

Definition:

```lean
def unseen : ℝ := ∫ k in (pairedRegion (S.eitherSide s))ᶜ, ‖x k‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.KickSelection.seen_eq`

The sum of three disjoint weights is the weight on the union.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.seen_eq (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable) :
  S.seen s x = PhyslibColdAtoms.Scattering.pairedWeight (S.eitherSide s) x
```

### `PhyslibColdAtoms.Scattering.KickSelection.partition`

The four admission cases account for the whole packet.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.partition (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  (h : S.Overlap s) : S.seen s x + S.unseen s x = ‖x‖ ^ 2
```

Hypotheses:

- `h : S.Overlap s`

### `PhyslibColdAtoms.Scattering.KickSelection.unseen_nonneg`

Nonnegativity of the rejected weight.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.unseen_nonneg
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) : 0 ≤ S.unseen s x
```

### `PhyslibColdAtoms.Scattering.KickSelection.boostTable`

A rejected station records a miss. No event is removed.

```lean
def PhyslibColdAtoms.Scattering.KickSelection.boostTable (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β) (i j : PhyslibQuantumMechanics.Bell.Click) : ℝ
```

Definition:

```lean
def boostTable (i j : Click) : ℝ :=
  (S.block s (S.joint s) a b x i j +
    (if j = none then S.single s a x i else 0) +
    (if i = none then S.single (-s) b x j else 0) +
    (if i = none ∧ j = none then S.unseen s x else 0)) / ‖x‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.KickSelection.boost_law`

The nine probabilities are nonnegative and sum to one.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_law (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β) (h : S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  (∀ (i j : PhyslibQuantumMechanics.Bell.Click), 0 ≤ S.boostTable s x a b i j) ∧
    ∑ i, ∑ j, S.boostTable s x a b i j = 1
```

Hypotheses:

- `h : S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.boost_left`

Alice's marginal has no dependence on Bob's setting.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_left (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  {α β β' : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β) (b' : PhyslibColdAtoms.Scattering.KickSetting β')
  (i : PhyslibQuantumMechanics.Bell.Click) :
  ∑ j, S.boostTable s x a b i j = ∑ j, S.boostTable s x a b' i j
```

### `PhyslibColdAtoms.Scattering.KickSelection.boost_right`

Bob's marginal has no dependence on Alice's setting.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_right
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) {α β α' : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (a' : PhyslibColdAtoms.Scattering.KickSetting α') (j : PhyslibQuantumMechanics.Bell.Click) :
  ∑ i, S.boostTable s x a b i j = ∑ i, S.boostTable s x a' b i j
```

### `PhyslibColdAtoms.Scattering.KickSelection.boost_miss`

All rejections on both sides contribute to the double miss.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_miss (S : PhyslibColdAtoms.Scattering.KickSelection)
  (s : PhyslibColdAtoms.Scattering.Space3) (x : PhyslibColdAtoms.Scattering.SquareIntegrable)
  {α β : ℝ} (a : PhyslibColdAtoms.Scattering.KickSetting α)
  (b : PhyslibColdAtoms.Scattering.KickSetting β) (h : S.Overlap s) (hx : 0 < ‖x‖ ^ 2) :
  1 - S.seen s x / ‖x‖ ^ 2 ≤ S.boostTable s x a b none none
```

Hypotheses:

- `h : S.Overlap s`
- `hx : 0 < ‖x‖ ^ 2`

### `PhyslibColdAtoms.Scattering.KickSelection.boost_product`

Single-atom detections on rung one are the only one-sided events
that change the correlation from +1.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_product
  (S : PhyslibColdAtoms.Scattering.KickSelection) (s : PhyslibColdAtoms.Scattering.Space3)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (h : S.Overlap s) :
  PhyslibColdAtoms.Scattering.clickProduct (S.boostTable s x a b) =
    (PhyslibColdAtoms.Scattering.clickProduct (S.block s (S.joint s) a b x) +
          (‖x‖ ^ 2 - PhyslibColdAtoms.Scattering.pairedWeight (S.joint s) x) -
        2 * (S.single s a x (some 1) + S.single (-s) b x (some 1))) /
      ‖x‖ ^ 2
```

Hypotheses:

- `h : S.Overlap s`

### `PhyslibColdAtoms.Scattering.KickSelection.boost_zero`

The stationary sector gives the original nine cells, even if
the incident packet has zero norm.

```lean
theorem PhyslibColdAtoms.Scattering.KickSelection.boost_zero (S : PhyslibColdAtoms.Scattering.KickSelection)
  (x : PhyslibColdAtoms.Scattering.SquareIntegrable) {α β : ℝ}
  (a : PhyslibColdAtoms.Scattering.KickSetting α) (b : PhyslibColdAtoms.Scattering.KickSetting β)
  (i j : PhyslibQuantumMechanics.Bell.Click) : S.boostTable 0 x a b i j = S.table a b x i j
```
