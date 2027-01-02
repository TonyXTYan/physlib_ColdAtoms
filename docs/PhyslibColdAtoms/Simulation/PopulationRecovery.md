# How often to observe moving particles

Module `PhyslibColdAtoms.Simulation.PopulationRecovery`, source [`PhyslibColdAtoms/Simulation/PopulationRecovery.lean`](../../../PhyslibColdAtoms/Simulation/PopulationRecovery.lean).

## Overview

Suppose the same particles are detected once each in two frames, possibly in
different orders. Each carries a conserved label such as the sign of a vortex.
If a particle moves at most `v * gap` and each measured position is within
`ε` of the true position, its partner lies within `r = v * gap + 2 * ε`.
When the initial true position lies more than `2 * r` from every other
particle of its label, this partner is the only candidate at both ends.
The same conclusion holds using the observed initial spacing instead, given
a bound on the displacement between paired observations.

A separate test only uses the data near a proposed link. If both ends are
well separated from their respective neighbours, the two matching rules
must accept it. No spacing test by itself establishes physical survival.
All distances use one common metric, including across any periodic seams.

## Key results

* `recovery_of_motion` allows motion and localisation error at both times.
* `recovery_of_observed` uses a displacement bound and observed start positions.
* `recovery_of_two_ends` tests a candidate without assuming a global pairing.
* `matching_of_mutual` connects finite sets of accepted pairs to the
  population balance and its bounds on changes of mean.
* `moving_pair` attains the reach with errors at both ends.
* `boundary_tie` shows why strict separation matters.

### `PhyslibColdAtoms.Simulation.PopulationRecovery.Frame`

Entries have indices local to the frame. Different entries can carry
the same label and can even coincide.

```lean
structure PhyslibColdAtoms.Simulation.PopulationRecovery.Frame.{u_1, u_2, u_3} (ι : Type u_1) (X : Type u_2)
  (S : Type u_3) : Type (max (max u_1 u_2) u_3)
```

Definition:

```lean
structure Frame (ι X S : Type*) where
  pos : ι → X
  label : ι → S
```

### `PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt`

The starting point is more than twice the reach from each other point
of its label. Only one index needs to pass this test.

```lean
def PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt.{u_1, u_3, u_4} {ι : Type u_1}
  {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X] (x : ι → X) (s : ι → S) (r : ℝ) (i : ι) : Prop
```

Definition:

```lean
def SeparatedAt (x : ι → X) (s : ι → S) (r : ℝ) (i : ι) : Prop :=
  ∀ k, k ≠ i → s k = s i → 2 * r < dist (x i) (x k)
```

### `PhyslibColdAtoms.Simulation.PopulationRecovery.Candidate`

Include the boundary of the search disc.

```lean
def PhyslibColdAtoms.Simulation.PopulationRecovery.Candidate.{u_1, u_2, u_3, u_4} {ι : Type u_1}
  {κ : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X]
  (a : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame ι X S)
  (b : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame κ X S) (r : ℝ) (i : ι) (j : κ) : Prop
```

Definition:

```lean
def Candidate (a : Frame ι X S) (b : Frame κ X S) (r : ℝ) (i : ι) (j : κ) : Prop :=
  a.label i = b.label j ∧ dist (a.pos i) (b.pos j) ≤ r
```

### `PhyslibColdAtoms.Simulation.PopulationRecovery.Isolated`

Both directions have exactly one candidate.

```lean
def PhyslibColdAtoms.Simulation.PopulationRecovery.Isolated.{u_1, u_2, u_3, u_4} {ι : Type u_1}
  {κ : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X]
  (a : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame ι X S)
  (b : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame κ X S) (r : ℝ) (i : ι) (j : κ) : Prop
```

Definition:

```lean
def Isolated (a : Frame ι X S) (b : Frame κ X S) (r : ℝ) (i : ι) (j : κ) : Prop :=
  Candidate a b r i j ∧
    (∀ l, Candidate a b r i l → l = j) ∧
    (∀ k, Candidate a b r k j → k = i)
```

### `PhyslibColdAtoms.Simulation.PopulationRecovery.Mutual`

Each endpoint chooses the other as its unique nearest neighbour of
the same label, subject to the reach. Discard ties in either direction.

```lean
def PhyslibColdAtoms.Simulation.PopulationRecovery.Mutual.{u_1, u_2, u_3, u_4} {ι : Type u_1}
  {κ : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X]
  (a : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame ι X S)
  (b : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame κ X S) (r : ℝ) (i : ι) (j : κ) : Prop
```

Definition:

```lean
def Mutual (a : Frame ι X S) (b : Frame κ X S) (r : ℝ) (i : ι) (j : κ) : Prop :=
  Candidate a b r i j ∧
    (∀ l, l ≠ j → b.label l = a.label i →
      dist (a.pos i) (b.pos j) < dist (a.pos i) (b.pos l)) ∧
    (∀ k, k ≠ i → a.label k = b.label j →
      dist (a.pos i) (b.pos j) < dist (a.pos k) (b.pos j))
```

### `PhyslibColdAtoms.Simulation.PopulationRecovery.RecoversAt`

In the row of index `i`, both matching rules and the candidate test
give exactly the specified partner `j`.

```lean
def PhyslibColdAtoms.Simulation.PopulationRecovery.RecoversAt.{u_1, u_2, u_3, u_4} {ι : Type u_1}
  {κ : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X]
  (a : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame ι X S)
  (b : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame κ X S) (r : ℝ) (i : ι) (j : κ) : Prop
```

Definition:

```lean
def RecoversAt (a : Frame ι X S) (b : Frame κ X S) (r : ℝ) (i : ι) (j : κ) : Prop :=
  ∀ l, (Candidate a b r i l ↔ l = j) ∧ (Isolated a b r i l ↔ l = j) ∧
    (Mutual a b r i l ↔ l = j)
```

### `PhyslibColdAtoms.Simulation.PopulationRecovery.Isolated.recovers`

With a sole candidate in both directions, every alternative of the
same label lies strictly further away, even if the candidate is at the limit.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationRecovery.Isolated.recovers.{u_1, u_2, u_3, u_4} {ι : Type u_1}
  {κ : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X]
  {a : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame ι X S}
  {b : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame κ X S} {r : ℝ} {i : ι} {j : κ}
  (h : PhyslibColdAtoms.Simulation.PopulationRecovery.Isolated a b r i j) :
  PhyslibColdAtoms.Simulation.PopulationRecovery.RecoversAt a b r i j
```

Hypotheses:

- `h : PhyslibColdAtoms.Simulation.PopulationRecovery.Isolated a b r i j`

### `PhyslibColdAtoms.Simulation.PopulationRecovery.recovery_of_two_ends`

A local certificate for a proposed link. There can be missing or extra
entries elsewhere. The conclusion concerns the matching rules alone.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationRecovery.recovery_of_two_ends.{u_1, u_2, u_3, u_4}
  {ι : Type u_1} {κ : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X]
  {a : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame ι X S}
  {b : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame κ X S} {r : ℝ} {i : ι} {j : κ}
  (hc : PhyslibColdAtoms.Simulation.PopulationRecovery.Candidate a b r i j)
  (ha : PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt a.pos a.label r i)
  (hb : PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt b.pos b.label r j) :
  PhyslibColdAtoms.Simulation.PopulationRecovery.RecoversAt a b r i j
```

Hypotheses:

- `hc : PhyslibColdAtoms.Simulation.PopulationRecovery.Candidate a b r i j`
- `ha : PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt a.pos a.label r i`
- `hb : PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt b.pos b.label r j`

### `PhyslibColdAtoms.Simulation.PopulationRecovery.recovery_of_observed`

Given the true label-preserving bijection and a bound on every measured
partner displacement, strict separation at the observed start alone suffices.
Apply at each index to recover the entire bijection.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationRecovery.recovery_of_observed.{u_1, u_2, u_3, u_4}
  {ι : Type u_1} {κ : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X]
  {a : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame ι X S}
  {b : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame κ X S} {r : ℝ} {i : ι} (e : ι ≃ κ)
  (hs : ∀ (k : ι), a.label k = b.label (e k)) (hd : ∀ (k : ι), dist (a.pos k) (b.pos (e k)) ≤ r)
  (hsep : PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt a.pos a.label r i) :
  PhyslibColdAtoms.Simulation.PopulationRecovery.RecoversAt a b r i (e i)
```

Hypotheses:

- `hs : ∀ (k : ι), a.label k = b.label (e k)`
- `hd : ∀ (k : ι), dist (a.pos k) (b.pos (e k)) ≤ r`
- `hsep : PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt a.pos a.label r i`

### `PhyslibColdAtoms.Simulation.PopulationRecovery.recovery_of_motion`

`x` and `y` are true positions indexed by the original particles.
The two frames contain each particle once, with partner `e k` for entry `k`.
The speed and gap enter through the assumed displacement bound `v * gap`.
Each measured endpoint can be wrong by `ε`. Only the initial true position
of the particle being followed needs the separation margin.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationRecovery.recovery_of_motion.{u_1, u_2, u_3, u_4}
  {ι : Type u_1} {κ : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X]
  {a : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame ι X S}
  {b : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame κ X S} {i : ι} (e : ι ≃ κ) (x y : ι → X)
  (v gap ε : ℝ) (hs : ∀ (k : ι), a.label k = b.label (e k))
  (ha : ∀ (k : ι), dist (x k) (a.pos k) ≤ ε) (hb : ∀ (k : ι), dist (y k) (b.pos (e k)) ≤ ε)
  (hm : ∀ (k : ι), dist (x k) (y k) ≤ v * gap)
  (hsep :
    PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt x a.label (v * gap + 2 * ε) i) :
  PhyslibColdAtoms.Simulation.PopulationRecovery.RecoversAt a b (v * gap + 2 * ε) i (e i)
```

Hypotheses:

- `hs : ∀ (k : ι), a.label k = b.label (e k)`
- `ha : ∀ (k : ι), dist (x k) (a.pos k) ≤ ε`
- `hb : ∀ (k : ι), dist (y k) (b.pos (e k)) ≤ ε`
- `hm : ∀ (k : ι), dist (x k) (y k) ≤ v * gap`
- `hsep : PhyslibColdAtoms.Simulation.PopulationRecovery.SeparatedAt x a.label (v * gap + 2 * ε) i`

### `PhyslibColdAtoms.Simulation.PopulationRecovery.matching_of_mutual`

A finite set of accepted pairs forms a partial matching, so that the
population balance applies even when the spacing test fails.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationRecovery.matching_of_mutual.{u_1, u_2, u_3, u_4}
  {ι : Type u_1} {κ : Type u_2} {X : Type u_3} {S : Type u_4} [PseudoMetricSpace X]
  {a : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame ι X S}
  {b : PhyslibColdAtoms.Simulation.PopulationRecovery.Frame κ X S} {r : ℝ} [DecidableEq ι]
  [DecidableEq κ] {s : Finset ι} {t : Finset κ} {L : Finset (ι × κ)}
  (h :
    ∀ p ∈ L,
      p.1 ∈ s ∧ p.2 ∈ t ∧ PhyslibColdAtoms.Simulation.PopulationRecovery.Mutual a b r p.1 p.2) :
  PhyslibColdAtoms.Simulation.PopulationBalance.Matching s t L
```

Hypotheses:

- `h : ∀ p ∈ L, p.1 ∈ s ∧ p.2 ∈ t ∧ PhyslibColdAtoms.Simulation.PopulationRecovery.Mutual a b r p.1 p.2`

### `PhyslibColdAtoms.Simulation.PopulationRecovery.moving_pair`

Two same-label particles start at zero and eight and move one unit to
the right. With opposite unit errors at the two times, both measured
displacements attain the reach of three. The second frame reverses the order.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationRecovery.moving_pair :
  have a := { pos := fun i => if i = true then 7 else -1, label := fun x => () };
  have b := { pos := fun i => if i = true then 2 else 10, label := fun x => () };
  ∀ (i : Bool),
    PhyslibColdAtoms.Simulation.PopulationRecovery.RecoversAt a b 3 i !i ∧
      dist (a.pos i) (b.pos !i) = 3
```

### `PhyslibColdAtoms.Simulation.PopulationRecovery.boundary_tie`

At exactly twice the reach a tie can block the true partner. The first
particle stays at zero. The other moves from two to one, equidistant from
the two starts. Both true displacements obey the bound.

```lean
theorem PhyslibColdAtoms.Simulation.PopulationRecovery.boundary_tie :
  have a := { pos := fun i => if i = true then 2 else 0, label := fun x => () };
  have b := { pos := fun i => if i = true then 1 else 0, label := fun x => () };
  dist (a.pos false) (a.pos true) = 2 * 1 ∧
    (∀ (i : Bool), PhyslibColdAtoms.Simulation.PopulationRecovery.Candidate a b 1 i i) ∧
      ¬PhyslibColdAtoms.Simulation.PopulationRecovery.Isolated a b 1 true true ∧
        ¬PhyslibColdAtoms.Simulation.PopulationRecovery.Mutual a b 1 true true
```
