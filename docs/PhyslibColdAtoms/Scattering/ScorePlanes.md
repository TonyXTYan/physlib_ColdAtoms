# Two supporting planes for the retuned score

Module `PhyslibColdAtoms.Scattering.ScorePlanes`, source [`PhyslibColdAtoms/Scattering/ScorePlanes.lean`](../../../PhyslibColdAtoms/Scattering/ScorePlanes.lean).

## Overview

Use p and q for the square roots of the relative mismatch and one-sided
allowances. To compare a trial rate with a fixed target, first bound
the product of the available excess and a linear function of p and q.
The square of this bound is controlled by the second moment expression.
All constants are rational. The proofs use nonnegative squares about
a common reference point.

## Key results

* `StripDesign.Tuned.room_target` bounds the product by an affine function.
* `StripDesign.Tuned.tangent_sq` bounds the square of that function.
* `StripDesign.Tuned.weight_target` translates a proposed trial count
  into a necessary bound on the joint weight.
* `StripDesign.Tuned.excess_target` performs the same comparison for
  the proposed excess on all incident pairs.

## Hypotheses

The supporting inequalities hold for nonnegative p and q. Their use as trial
bounds requires the corresponding scan and second moment estimates.

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.room`

Available excess after the mismatch and one-sided penalties,
before division by the relative seen weight.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.Tuned.room (p q : ℝ) : ℝ
```

Definition:

```lean
def room (p q : ℝ) : ℝ :=
  0.08632 - 0.130036937060206 * p - 2.04355 * p ^ 2 - 1.734 * q ^ 2
```

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.target`

Affine function of the two relative error amplitudes used
to test the required joint weight.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.Tuned.target (p q : ℝ) : ℝ
```

Definition:

```lean
def target (p q : ℝ) : ℝ :=
  0.86480688242795 + 3.75731356336292 * p + 5.68915074924896 * q
```

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.tangent`

Common affine bound linking the scan and second moment estimates.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.Tuned.tangent (p q : ℝ) : ℝ
```

Definition:

```lean
def tangent (p q : ℝ) : ℝ :=
  0.098251930524893 + 0.018362904284036 * p + 0.021263105962064 * q
```

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.room_target`

The loss of scan excess pays for the increase of the affine target.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.room_target {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
  PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q *
      PhyslibColdAtoms.Scattering.StripDesign.Tuned.target p q ≤
    PhyslibColdAtoms.Scattering.StripDesign.Tuned.tangent p q
```

Hypotheses:

- `hp : 0 ≤ p`
- `hq : 0 ≤ q`

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.tangent_sq`

The square of the affine bound fits under the scaled second moment
polynomial on the whole nonnegative quadrant.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.tangent_sq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
  PhyslibColdAtoms.Scattering.StripDesign.Tuned.tangent p q ^ 2 ≤
    2674164742763972e-17 *
      (((0.379 + 4.25 * p ^ 2) * (1 + q ^ 2) -
          PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q / 8) *
        (1 + q ^ 2))
```

Hypotheses:

- `hp : 0 ≤ p`
- `hq : 0 ≤ q`

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.scan_le`

The scan bounds the available margin even at the best choice of
comparison parameter.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.scan_le {D : PhyslibColdAtoms.Scattering.StripDesign}
  {J : D.Allowance} (E : D.Tuned J) :
  E.z * (1 + √E.ρ ^ 2) ≤ PhyslibColdAtoms.Scattering.StripDesign.Tuned.room √E.δ √E.ρ
```

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.weight_target_of_sq`

Compare a proposed count with any squared affine bound of the same
form. The scale k is a lower bound on the required squared score per
unit of second moment.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.weight_target_of_sq
  {D : PhyslibColdAtoms.Scattering.StripDesign} {J : D.Allowance} (E : D.Tuned J) {k : ℝ}
  {P : ℝ → ℝ → ℝ} (hn : 1536 * E.v ≤ 782312311035 * E.fraction * E.z ^ 2) (hk : 0 ≤ k)
  (h : k * E.v ≤ D.share * E.T * E.z ^ 2)
  (hP :
    ∀ {p q : ℝ},
      0 ≤ p →
        0 ≤ q →
          0 ≤ PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q →
            (PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q * P p q) ^ 2 ≤
              k *
                (((0.379 + 4.25 * p ^ 2) * (1 + q ^ 2) -
                    PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q / 8) *
                  (1 + q ^ 2))) :
  P √E.δ √E.ρ ≤ √D.share * √E.T
```

Hypotheses:

- `hn : 1536 * E.v ≤ 782312311035 * E.fraction * E.z ^ 2`
- `hk : 0 ≤ k`
- `h : k * E.v ≤ D.share * E.T * E.z ^ 2`
- `hP : ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → 0 ≤ PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q → (PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q * P p q) ^ 2 ≤ k * (((0.379 + 4.25 * p ^ 2) * (1 + q ^ 2) - PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q / 8) * (1 + q ^ 2))`

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.weight_target`

At the proposed count, the required square root of the joint weight
must lie above the affine target. The first step selects the active
second moment bound by ruling out a large mismatch.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.weight_target
  {D : PhyslibColdAtoms.Scattering.StripDesign} {J : D.Allowance} (E : D.Tuned J)
  (hn : 1536 * E.v ≤ 782312311035 * E.fraction * E.z ^ 2) :
  PhyslibColdAtoms.Scattering.StripDesign.Tuned.target √E.δ √E.ρ ≤ √D.share * √E.T
```

Hypotheses:

- `hn : 1536 * E.v ≤ 782312311035 * E.fraction * E.z ^ 2`

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.excessTarget`

Affine target for the second objective, the CHSH excess
on all pairs.

```lean
def PhyslibColdAtoms.Scattering.StripDesign.Tuned.excessTarget (p q : ℝ) : ℝ
```

Definition:

```lean
def excessTarget (p q : ℝ) : ℝ :=
  1.12740022799298 + 1.76662600029831 * p + 2.80490437060684 * q
```

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.excess_target_of_sq`

A lower bound on the excess forces a lower bound on the joint
amplitude from any matching squared affine estimate.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.excess_target_of_sq
  {D : PhyslibColdAtoms.Scattering.StripDesign} {J : D.Allowance} (E : D.Tuned J) {k : ℝ}
  {P : ℝ → ℝ → ℝ} (hk : 0 < k) (hl : k ≤ D.share * E.T * E.z)
  (hP :
    ∀ {p q : ℝ},
      0 ≤ p →
        0 ≤ q →
          PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q * P p q ^ 2 ≤ k * (1 + q ^ 2)) :
  P √E.δ √E.ρ ≤ √D.share * √E.T
```

Hypotheses:

- `hk : 0 < k`
- `hl : k ≤ D.share * E.T * E.z`
- `hP : ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → PhyslibColdAtoms.Scattering.StripDesign.Tuned.room p q * P p q ^ 2 ≤ k * (1 + q ^ 2)`

### `PhyslibColdAtoms.Scattering.StripDesign.Tuned.excess_target`

A proposed all-pair excess at the stated level would also require
the joint weight to reach a particular affine target.

```lean
theorem PhyslibColdAtoms.Scattering.StripDesign.Tuned.excess_target
  {D : PhyslibColdAtoms.Scattering.StripDesign} {J : D.Allowance} (E : D.Tuned J)
  (hx : 1009237742746e-20 ≤ E.fraction * E.z) :
  PhyslibColdAtoms.Scattering.StripDesign.Tuned.excessTarget √E.δ √E.ρ ≤ √D.share * √E.T
```

Hypotheses:

- `hx : 1009237742746e-20 ≤ E.fraction * E.z`
