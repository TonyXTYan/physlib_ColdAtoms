# When vertex samples recover the winding of a field

Module `PhyslibColdAtoms.Simulation.VortexSampling`, source [`PhyslibColdAtoms/Simulation/VortexSampling.lean`](../../../PhyslibColdAtoms/Simulation/VortexSampling.lean).

## Overview

On each edge of an oriented face, follow a continuous real phase of the nonzero
complex field, measured in turns. Each edge can choose its own starting branch.
The sum of the four phase changes is independent of those choices.

If the phase changes by less than half a turn in magnitude on each edge, the
shortest increments between the four vertex samples recover this sum. A bound
on the phase derivative times the sample spacing suffices. On a spacetime face
this product can use a spatial gradient on one edge and a temporal frequency
on the next. Errors of at most `ε` turns at each vertex cost a margin of `2ε`
on every edge.

The continuous edge lifts and any derivative bounds are hypotheses. Regular
samples alone can miss whole turns. If a continuous field fills the face, a
nonzero recovered winding forces a zero away from the sampled edges. This
gives neither the number of zeros nor their positions or connections.

## Key results

* `liftedTurns_eq` and `liftedTurns_integer` give the same integer total
  for any two continuous lifts.
* `winding_of_short_edges` recovers the lifted total from four vertex phases.
* `winding_stable` bounds the effect of circular errors, including a change
  of branch at a sample.
* `winding_of_rate` combines the rate, spacing and error bounds.
* `exists_zero_of_winding` forces a zero in a simply connected, locally
  path-connected filling when the recovered winding is nonzero.
* `exists_zero_in_convex_face` applies the short-edge criterion directly
  on a convex region such as a closed rectangle.
* `quarter_turns` and `missed_turns` exhibit a resolved winding and aliasing.

### `PhyslibColdAtoms.Simulation.VortexSampling.phase`

Unit complex phase of a real number of turns.

```lean
def PhyslibColdAtoms.Simulation.VortexSampling.phase (u : ℝ) : Circle
```

Definition:

```lean
noncomputable def phase (u : ℝ) : Circle := Circle.exp (u * (2 * π))
```

### `PhyslibColdAtoms.Simulation.VortexSampling.phase_eq_iff`

Two representatives of the same phase differ by a whole number of turns.

```lean
theorem PhyslibColdAtoms.Simulation.VortexSampling.phase_eq_iff {a b : ℝ} :
  PhyslibColdAtoms.Simulation.VortexSampling.phase a =
      PhyslibColdAtoms.Simulation.VortexSampling.phase b ↔
    ∃ k, a = b + ↑k
```

### `PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace`

On edge `i` the parameter runs from zero to `h i` towards vertex `i + 1`
modulo four. The field `ψ` is continuous, nonzero and agrees at the joins.
The continuous lift `φ` represents its normalised value and agrees with the
vertex sample `p i` up to whole turns.

```lean
structure PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace (ψ : Fin 4 → ℝ → ℂ) (p h : Fin 4 → ℝ)
  (φ : Fin 4 → ℝ → ℝ) : Prop
```

Definition:

```lean
structure LiftedFace (ψ : Fin 4 → ℝ → ℂ) (p h : Fin 4 → ℝ) (φ : Fin 4 → ℝ → ℝ) : Prop where
  spacing (i) : 0 < h i
  field_continuous (i) : ContinuousOn (ψ i) (Icc 0 (h i))
  nonzero (i) (x) : x ∈ Icc 0 (h i) → ψ i x ≠ 0
  join (i) : ψ i (h i) = ψ (i + 1) 0
  continuous (i) : ContinuousOn (φ i) (Icc 0 (h i))
  lift (i) (x) : x ∈ Icc 0 (h i) → (phase (φ i x) : ℂ) = ψ i x / ↑‖ψ i x‖
  sample (i) : phase (φ i 0) = phase (p i)
```

### `PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns`

Total change of the lifted phase round the four oriented edges, in turns.

```lean
def PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns (φ : Fin 4 → ℝ → ℝ) (h : Fin 4 → ℝ) : ℝ
```

Definition:

```lean
noncomputable def liftedTurns (φ : Fin 4 → ℝ → ℝ) (h : Fin 4 → ℝ) : ℝ :=
  ∑ i, (φ i (h i) - φ i 0)
```

### `PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns_eq`

Two choices of continuous lifts of the same field give the same total,
even when the vertex representatives differ. On each connected interval
the difference of the lifts is constant by uniqueness for the circle covering.

```lean
theorem PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns_eq {ψ : Fin 4 → ℝ → ℂ} {p q h : Fin 4 → ℝ}
  {φ χ : Fin 4 → ℝ → ℝ} (A : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ)
  (B : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ q h χ) :
  PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns φ h =
    PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns χ h
```

Hypotheses:

- `A : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ`
- `B : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ q h χ`

### `PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns_integer`

Around a closed boundary the total is an integer even at arbitrarily
coarse spacing. Only whole turns can separate the branches at a join.

```lean
theorem PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns_integer {ψ : Fin 4 → ℝ → ℂ} {p h : Fin 4 → ℝ}
  {φ : Fin 4 → ℝ → ℝ} (A : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ) :
  ∃ n, PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns φ h = ↑n
```

Hypotheses:

- `A : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ`

### `PhyslibColdAtoms.Simulation.VortexSampling.step_of_short_edge`

On a sufficiently short edge the sampled principal increment equals the
actual change of the lift, whatever its starting branch.

```lean
theorem PhyslibColdAtoms.Simulation.VortexSampling.step_of_short_edge {ψ : Fin 4 → ℝ → ℂ} {p h : Fin 4 → ℝ}
  {φ : Fin 4 → ℝ → ℝ} (A : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ)
  (i : Fin 4) (hd : |φ i (h i) - φ i 0| < 1 / 2) :
  PhyslibColdAtoms.Simulation.VortexCell.step (p i) (p (i + 1)) = φ i (h i) - φ i 0
```

Hypotheses:

- `A : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ`
- `hd : |φ i (h i) - φ i 0| < 1 / 2`

### `PhyslibColdAtoms.Simulation.VortexSampling.winding_of_short_edges`

A strict half-turn bound on the net change of each continuous lift
guarantees recovery of the boundary winding.

```lean
theorem PhyslibColdAtoms.Simulation.VortexSampling.winding_of_short_edges {ψ : Fin 4 → ℝ → ℂ}
  {p h : Fin 4 → ℝ} {φ : Fin 4 → ℝ → ℝ}
  (A : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ)
  (hd : ∀ (i : Fin 4), |φ i (h i) - φ i 0| < 1 / 2) :
  PhyslibColdAtoms.Simulation.VortexCell.Regular p ∧
    ↑(PhyslibColdAtoms.Simulation.VortexCell.winding p) =
      PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns φ h
```

Hypotheses:

- `A : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ`
- `hd : ∀ (i : Fin 4), |φ i (h i) - φ i 0| < 1 / 2`

### `PhyslibColdAtoms.Simulation.VortexSampling.winding_stable`

If the errors at the vertices are at most `ε` turns in circular distance,
a strict margin of `2ε` below half a turn on each sampled edge preserves winding.
The two endpoint errors can have opposite signs.

```lean
theorem PhyslibColdAtoms.Simulation.VortexSampling.winding_stable {p q : Fin 4 → ℝ} {ε : ℝ}
  (herr : ∀ (i : Fin 4), |PhyslibColdAtoms.Simulation.VortexCell.step (p i) (q i)| ≤ ε)
  (hmargin :
    ∀ (i : Fin 4),
      |PhyslibColdAtoms.Simulation.VortexCell.step (p i) (p (i + 1))| + 2 * ε < 1 / 2) :
  PhyslibColdAtoms.Simulation.VortexCell.Regular q ∧
    PhyslibColdAtoms.Simulation.VortexCell.winding q =
      PhyslibColdAtoms.Simulation.VortexCell.winding p
```

Hypotheses:

- `herr : ∀ (i : Fin 4), |PhyslibColdAtoms.Simulation.VortexCell.step (p i) (q i)| ≤ ε`
- `hmargin : ∀ (i : Fin 4), |PhyslibColdAtoms.Simulation.VortexCell.step (p i) (p (i + 1))| + 2 * ε < 1 / 2`

### `PhyslibColdAtoms.Simulation.VortexSampling.winding_of_rate`

A bound `R i` in turns per unit length or time on each phase derivative
gives a sampling rule with vertex errors. The spacing times that bound, plus
twice the error, must be strictly less than half a turn.

```lean
theorem PhyslibColdAtoms.Simulation.VortexSampling.winding_of_rate {ψ : Fin 4 → ℝ → ℂ} {p q h : Fin 4 → ℝ}
  {φ : Fin 4 → ℝ → ℝ} (A : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ)
  {ω : Fin 4 → ℝ → ℝ} {R : Fin 4 → ℝ} {ε : ℝ}
  (hd : ∀ (i : Fin 4), ∀ x ∈ Set.Icc 0 (h i), HasDerivWithinAt (φ i) (ω i x) (Set.Icc 0 (h i)) x)
  (hr : ∀ (i : Fin 4), ∀ x ∈ Set.Ico 0 (h i), |ω i x| ≤ R i)
  (herr : ∀ (i : Fin 4), |PhyslibColdAtoms.Simulation.VortexCell.step (p i) (q i)| ≤ ε)
  (hs : ∀ (i : Fin 4), R i * h i + 2 * ε < 1 / 2) :
  PhyslibColdAtoms.Simulation.VortexCell.Regular q ∧
    ↑(PhyslibColdAtoms.Simulation.VortexCell.winding q) =
      PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns φ h
```

Hypotheses:

- `A : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ`
- `hd : ∀ (i : Fin 4), ∀ x ∈ Set.Icc 0 (h i), HasDerivWithinAt (φ i) (ω i x) (Set.Icc 0 (h i)) x`
- `hr : ∀ (i : Fin 4), ∀ x ∈ Set.Ico 0 (h i), |ω i x| ≤ R i`
- `herr : ∀ (i : Fin 4), |PhyslibColdAtoms.Simulation.VortexCell.step (p i) (q i)| ≤ ε`
- `hs : ∀ (i : Fin 4), R i * h i + 2 * ε < 1 / 2`

### `PhyslibColdAtoms.Simulation.VortexSampling.Filling`

A continuous field on the filled face restricts to the four edge fields
along paths which close in the domain. Take `X` to be the closed face itself
to localise the resulting zero to that face.

```lean
structure PhyslibColdAtoms.Simulation.VortexSampling.Filling.{u_1} {X : Type u_1} [TopologicalSpace X]
  (ψ : Fin 4 → ℝ → ℂ) (h : Fin 4 → ℝ) (f : X → ℂ) (γ : Fin 4 → ℝ → X) : Prop
```

Definition:

```lean
structure Filling (ψ : Fin 4 → ℝ → ℂ) (h : Fin 4 → ℝ)
    (f : X → ℂ) (γ : Fin 4 → ℝ → X) : Prop where
  continuous : Continuous f
  edge (i) : ContinuousOn (γ i) (Icc 0 (h i))
  join (i) : γ i (h i) = γ (i + 1) 0
  restrict (i) (x) : x ∈ Icc 0 (h i) → f (γ i x) = ψ i x
```

### `PhyslibColdAtoms.Simulation.VortexSampling.exists_zero_of_winding`

A nonzero recovered winding forces a zero away from all four edge paths.
Supply the recovery equality from `winding_of_short_edges` or `winding_of_rate`.
Otherwise an everywhere nonzero field would admit one continuous phase on
the filling, whose changes telescope around the closed boundary.

```lean
theorem PhyslibColdAtoms.Simulation.VortexSampling.exists_zero_of_winding.{u_1} {ψ : Fin 4 → ℝ → ℂ}
  {p q h : Fin 4 → ℝ} {φ : Fin 4 → ℝ → ℝ} {X : Type u_1} [TopologicalSpace X] {f : X → ℂ}
  {γ : Fin 4 → ℝ → X} [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  (A : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ)
  (B : PhyslibColdAtoms.Simulation.VortexSampling.Filling ψ h f γ)
  (hrecover :
    ↑(PhyslibColdAtoms.Simulation.VortexCell.winding q) =
      PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns φ h)
  (hw : PhyslibColdAtoms.Simulation.VortexCell.winding q ≠ 0) :
  ∃ z, f z = 0 ∧ ∀ (i : Fin 4), ∀ x ∈ Set.Icc 0 (h i), z ≠ γ i x
```

Hypotheses:

- `[SimplyConnectedSpace X]`
- `[LocallyPathConnectedSpace X]`
- `A : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ`
- `B : PhyslibColdAtoms.Simulation.VortexSampling.Filling ψ h f γ`
- `hrecover : ↑(PhyslibColdAtoms.Simulation.VortexCell.winding q) = PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns φ h`
- `hw : PhyslibColdAtoms.Simulation.VortexCell.winding q ≠ 0`

### `PhyslibColdAtoms.Simulation.VortexSampling.exists_zero_in_convex_face`

On a convex face, nonzero sampled winding and the strict half-turn
bound force a zero of the continuous field away from the four edge paths.
If those paths trace the whole boundary, the zero lies in the interior.

```lean
theorem PhyslibColdAtoms.Simulation.VortexSampling.exists_zero_in_convex_face.{u_2} {ψ : Fin 4 → ℝ → ℂ}
  {p h : Fin 4 → ℝ} {φ : Fin 4 → ℝ → ℝ} {E : Type u_2} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {F : ↑s → ℂ} {path : Fin 4 → ℝ → ↑s} (hs : Convex ℝ s)
  (A : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ)
  (B : PhyslibColdAtoms.Simulation.VortexSampling.Filling ψ h F path)
  (hd : ∀ (i : Fin 4), |φ i (h i) - φ i 0| < 1 / 2)
  (hw : PhyslibColdAtoms.Simulation.VortexCell.winding p ≠ 0) :
  ∃ z, F z = 0 ∧ ∀ (i : Fin 4), ∀ x ∈ Set.Icc 0 (h i), z ≠ path i x
```

Hypotheses:

- `hs : Convex ℝ s`
- `A : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ`
- `B : PhyslibColdAtoms.Simulation.VortexSampling.Filling ψ h F path`
- `hd : ∀ (i : Fin 4), |φ i (h i) - φ i 0| < 1 / 2`
- `hw : PhyslibColdAtoms.Simulation.VortexCell.winding p ≠ 0`

### `PhyslibColdAtoms.Simulation.VortexSampling.quarter_turns`

A unit-amplitude field making one quarter turn on each unit edge.
Errors up to a tenth of a turn at each vertex still give winding one.

```lean
theorem PhyslibColdAtoms.Simulation.VortexSampling.quarter_turns :
  have p := fun i => ↑↑i / 4;
  have φ := fun i x => (↑↑i + x) / 4;
  PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace
      (fun i x => ↑(PhyslibColdAtoms.Simulation.VortexSampling.phase (φ i x))) p (fun x => 1) φ ∧
    ∀ (q : Fin 4 → ℝ),
      (∀ (i : Fin 4), |PhyslibColdAtoms.Simulation.VortexCell.step (p i) (q i)| ≤ 1 / 10) →
        PhyslibColdAtoms.Simulation.VortexCell.Regular q ∧
          PhyslibColdAtoms.Simulation.VortexCell.winding q = 1
```

### `PhyslibColdAtoms.Simulation.VortexSampling.missed_turns`

One complete turn along each edge produces four turns in total.
All four phases at the vertices are zero modulo one, giving a regular
sample with winding zero.

```lean
theorem PhyslibColdAtoms.Simulation.VortexSampling.missed_turns :
  have φ := fun x x_1 => x_1;
  have p := fun x => 0;
  PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace
      (fun i x => ↑(PhyslibColdAtoms.Simulation.VortexSampling.phase (φ i x))) p (fun x => 1) φ ∧
    PhyslibColdAtoms.Simulation.VortexCell.Regular p ∧
      PhyslibColdAtoms.Simulation.VortexCell.winding p = 0 ∧
        (PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns φ fun x => 1) = 4
```
