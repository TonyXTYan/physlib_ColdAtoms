# Random collisions one trial at a time

Module `PhyslibColdAtoms.Simulation.JumpStep`, source [`PhyslibColdAtoms/Simulation/JumpStep.lean`](../../../PhyslibColdAtoms/Simulation/JumpStep.lean).

## Overview

Particle simulations of a gas draw collisions by trials: propose an event, keep it with some
probability, carry it out. This file proves what such a trial does, for any state space.

* **The rate.** A proposal drawn with density `q`, kept with probability `a` and then carried out
  with probability `min 1 (h r / (q a))` happens with probability `min (q a) (h r)`: exactly
  `h` times the wanted rate `r`, whatever `q` and `a` are, until `h r` exceeds `q a`.
* **The equilibrium.** If the rates satisfy detailed balance, the step keeps the equilibrium for
  every step length `h` for which it is defined, not only for small ones, and steps can be combined
  in any order.
* **What can go wrong.** A step chosen by looking at the state can destroy an equilibrium that every
  single step keeps. It is safe if the quantity looked at does not change in the step.

## Key results

* `keep_mul_min`, `sum_marks` : the rate of a trial, one mark and all marks.
* `jumpStep`, `isReversible_jumpStep`, `invariant_jumpStep` : one trial from a rate kernel.
* `invariant_foldr`, `invariant_mix` : steps in any order, steps chosen at random.
* `invariant_piecewise`, `not_invariant_piecewise` : steps chosen by the state.

The steps are mathematical kernels. That a program implements them is not part of the statement.

## A. The rate of one trial

### `PhyslibColdAtoms.Simulation.keep_mul_min`

A proposal that is kept with probability `a` and then carried out with probability
`min 1 (p / a)` happens with probability `min a p`.

```lean
theorem PhyslibColdAtoms.Simulation.keep_mul_min {a p : ℝ} (ha : 0 < a) : a * min 1 (p / a) = min a p
```

Hypotheses:

- `ha : 0 < a`

### `PhyslibColdAtoms.Simulation.lost_eq`

The part of the wanted probability `p` that is lost at `p > a`.

```lean
theorem PhyslibColdAtoms.Simulation.lost_eq (a p : ℝ) : p - min a p = max 0 (p - a)
```

### `PhyslibColdAtoms.Simulation.sum_marks`

**All marks together**: marks `z` are proposed with probability `q z`, kept with probability
`a z`, and carried out with probability `min 1 (h R z / (q z a z))`. If nothing is cut off, events
happen with probability `h ∑ R z`: neither `q` nor `a` matters.

```lean
theorem PhyslibColdAtoms.Simulation.sum_marks.{u_1} {Z : Type u_1} (s : Finset Z) {q a R : Z → ℝ} {h : ℝ}
  (hq : ∀ z ∈ s, 0 < q z) (ha : ∀ z ∈ s, 0 < a z) (hc : ∀ z ∈ s, h * R z ≤ q z * a z) :
  ∑ z ∈ s, q z * (a z * min 1 (h * R z / q z / a z)) = h * ∑ z ∈ s, R z
```

Hypotheses:

- `hq : ∀ z ∈ s, 0 < q z`
- `ha : ∀ z ∈ s, 0 < a z`
- `hc : ∀ z ∈ s, h * R z ≤ q z * a z`

### `PhyslibColdAtoms.Simulation.sum_marks_lost`

In general every mark loses what lies above `q z a z`, and nothing else.

```lean
theorem PhyslibColdAtoms.Simulation.sum_marks_lost.{u_1} {Z : Type u_1} (s : Finset Z) {q a R : Z → ℝ}
  {h : ℝ} (hq : ∀ z ∈ s, 0 < q z) (ha : ∀ z ∈ s, 0 < a z) :
  h * ∑ z ∈ s, R z - ∑ z ∈ s, q z * (a z * min 1 (h * R z / q z / a z)) =
    ∑ z ∈ s, max 0 (h * R z - q z * a z)
```

Hypotheses:

- `hq : ∀ z ∈ s, 0 < q z`
- `ha : ∀ z ∈ s, 0 < a z`

### `PhyslibColdAtoms.Simulation.trials_ge`

**Trials needed**: `M` trials, each of which carries out at most one event, cannot give more
than `M` expected events, so a step without losses needs at least as many trials as it has
events.

```lean
theorem PhyslibColdAtoms.Simulation.trials_ge.{u_1} {Z : Type u_1} (s : Finset Z) {q a R : Z → ℝ} {h : ℝ}
  {M : ℕ} (hM : M ≠ 0) (hq : ∀ z ∈ s, 0 ≤ q z) (hq1 : ∑ z ∈ s, q z ≤ 1) (ha : ∀ z ∈ s, a z ≤ 1)
  (hc : ∀ z ∈ s, h / ↑M * R z ≤ q z * a z) : h * ∑ z ∈ s, R z ≤ ↑M
```

Hypotheses:

- `hM : M ≠ 0`
- `hq : ∀ z ∈ s, 0 ≤ q z`
- `hq1 : ∑ z ∈ s, q z ≤ 1`
- `ha : ∀ z ∈ s, a z ≤ 1`
- `hc : ∀ z ∈ s, h / ↑M * R z ≤ q z * a z`

### `PhyslibColdAtoms.Simulation.mean_round`

Rounding a mean number `x` of trials up with probability `x - ⌊x⌋` keeps the mean.

```lean
theorem PhyslibColdAtoms.Simulation.mean_round (x : ℝ) :
  (1 - Int.fract x) * ↑⌊x⌋ + Int.fract x * (↑⌊x⌋ + 1) = x
```

### One random number for several branches

The branches are laid side by side on the line, and one number `u`, uniform on `[0, B)`, picks the
branch in which it falls.

### `PhyslibColdAtoms.Simulation.volume_branch`

The part of `[0, B)` in which branch `i` is picked, `S` the running sums.

```lean
theorem PhyslibColdAtoms.Simulation.volume_branch (S : ℕ → ℝ) (B : ℝ) (i : ℕ) (h0 : 0 ≤ S i) :
  MeasureTheory.volume (Set.Ico (S i) (S (i + 1)) ∩ Set.Ico 0 B) =
    ENNReal.ofReal (min (S (i + 1)) B - S i)
```

Hypotheses:

- `h0 : 0 ≤ S i`

### `PhyslibColdAtoms.Simulation.volume_branch_of_le`

Below the bound every branch gets its full rate.

```lean
theorem PhyslibColdAtoms.Simulation.volume_branch_of_le (S : ℕ → ℝ) {B : ℝ} (i : ℕ) (h0 : 0 ≤ S i)
  (h : S (i + 1) ≤ B) :
  MeasureTheory.volume (Set.Ico (S i) (S (i + 1)) ∩ Set.Ico 0 B) = ENNReal.ofReal (S (i + 1) - S i)
```

Hypotheses:

- `h0 : 0 ≤ S i`
- `h : S (i + 1) ≤ B`

### `PhyslibColdAtoms.Simulation.volume_branch_of_ge`

Above the bound the loss is not shared: a branch that starts beyond `B` is never picked.

```lean
theorem PhyslibColdAtoms.Simulation.volume_branch_of_ge (S : ℕ → ℝ) {B : ℝ} (i : ℕ) (h0 : 0 ≤ S i)
  (h : B ≤ S i) : MeasureTheory.volume (Set.Ico (S i) (S (i + 1)) ∩ Set.Ico 0 B) = 0
```

Hypotheses:

- `h0 : 0 ≤ S i`
- `h : B ≤ S i`

## B. One trial as a step of a Markov chain

### `PhyslibColdAtoms.Simulation.jumpStep`

**One trial.** `Q x` is the measure of the events from `x`: `Q x B` is the probability that the
trial takes `x` into `B` by an event. Otherwise nothing happens.

```lean
def PhyslibColdAtoms.Simulation.jumpStep.{u_1} {α : Type u_1} [MeasurableSpace α]
  (Q : ProbabilityTheory.Kernel α α) [ProbabilityTheory.IsSFiniteKernel Q] :
  ProbabilityTheory.Kernel α α
```

Definition:

```lean
noncomputable def jumpStep (Q : Kernel α α) [IsSFiniteKernel Q] : Kernel α α :=
  Q + Kernel.withDensity Kernel.id fun x _ => 1 - Q x Set.univ
```

### `PhyslibColdAtoms.Simulation.jumpStep_apply`

```lean
theorem PhyslibColdAtoms.Simulation.jumpStep_apply.{u_1} {α : Type u_1} [MeasurableSpace α]
  (Q : ProbabilityTheory.Kernel α α) [ProbabilityTheory.IsSFiniteKernel Q] {B : Set α}
  (hB : MeasurableSet B) (x : α) :
  ((PhyslibColdAtoms.Simulation.jumpStep Q) x) B = (Q x) B + (1 - (Q x) Set.univ) * B.indicator 1 x
```

Hypotheses:

- `[ProbabilityTheory.IsSFiniteKernel Q]`
- `hB : MeasurableSet B`

### `PhyslibColdAtoms.Simulation.isMarkovKernel_jumpStep`

The step is a probability law as long as the events have probability at most one.

```lean
theorem PhyslibColdAtoms.Simulation.isMarkovKernel_jumpStep.{u_1} {α : Type u_1} [MeasurableSpace α]
  (Q : ProbabilityTheory.Kernel α α) [ProbabilityTheory.IsSFiniteKernel Q]
  (h : ∀ (x : α), (Q x) Set.univ ≤ 1) :
  ProbabilityTheory.IsMarkovKernel (PhyslibColdAtoms.Simulation.jumpStep Q)
```

Hypotheses:

- `[ProbabilityTheory.IsSFiniteKernel Q]`
- `h : ∀ (x : α), (Q x) Set.univ ≤ 1`

### `PhyslibColdAtoms.Simulation.isReversible_jumpStep`

**Detailed balance of the events is detailed balance of the step**, for every step length.

```lean
theorem PhyslibColdAtoms.Simulation.isReversible_jumpStep.{u_1} {α : Type u_1} [MeasurableSpace α]
  {Q : ProbabilityTheory.Kernel α α} [ProbabilityTheory.IsSFiniteKernel Q]
  {π : MeasureTheory.Measure α} (h : Q.IsReversible π) :
  (PhyslibColdAtoms.Simulation.jumpStep Q).IsReversible π
```

Hypotheses:

- `[ProbabilityTheory.IsSFiniteKernel Q]`
- `h : Q.IsReversible π`

### `PhyslibColdAtoms.Simulation.invariant_jumpStep`

**The equilibrium is kept exactly**, however long the step is, as long as the events have
probability at most one.

```lean
theorem PhyslibColdAtoms.Simulation.invariant_jumpStep.{u_1} {α : Type u_1} [MeasurableSpace α]
  {Q : ProbabilityTheory.Kernel α α} [ProbabilityTheory.IsSFiniteKernel Q]
  {π : MeasureTheory.Measure α} (h : Q.IsReversible π) (h1 : ∀ (x : α), (Q x) Set.univ ≤ 1) :
  (PhyslibColdAtoms.Simulation.jumpStep Q).Invariant π
```

Hypotheses:

- `[ProbabilityTheory.IsSFiniteKernel Q]`
- `h : Q.IsReversible π`
- `h1 : ∀ (x : α), (Q x) Set.univ ≤ 1`

### `PhyslibColdAtoms.Simulation.isReversible_add`

Several kinds of events, each in balance with its own reverse.

```lean
theorem PhyslibColdAtoms.Simulation.isReversible_add.{u_1} {α : Type u_1} [MeasurableSpace α]
  {Q : ProbabilityTheory.Kernel α α} {π : MeasureTheory.Measure α}
  {R : ProbabilityTheory.Kernel α α} (h : Q.IsReversible π) (h' : R.IsReversible π) :
  (Q + R).IsReversible π
```

Hypotheses:

- `h : Q.IsReversible π`
- `h' : R.IsReversible π`

### `PhyslibColdAtoms.Simulation.isReversible_withDensity`

**Events with a density**: proposals `ρ`, the same from everywhere, with a rate `w x y` that
satisfies detailed balance `f x w x y = f y w y x` against the density `f` of the equilibrium.

```lean
theorem PhyslibColdAtoms.Simulation.isReversible_withDensity.{u_1} {α : Type u_1} [MeasurableSpace α]
  {ρ : MeasureTheory.Measure α} [MeasureTheory.SFinite ρ] {f : α → ENNReal} {w : α → α → ENNReal}
  (hf : Measurable f) (hw : Measurable (Function.uncurry w))
  (hb : ∀ (x y : α), f x * w x y = f y * w y x) :
  ((ProbabilityTheory.Kernel.const α ρ).withDensity w).IsReversible (ρ.withDensity f)
```

Hypotheses:

- `[MeasureTheory.SFinite ρ]`
- `hf : Measurable f`
- `hw : Measurable (Function.uncurry w)`
- `hb : ∀ (x y : α), f x * w x y = f y * w y x`

## C. Combining steps

### `PhyslibColdAtoms.Simulation.invariant_foldr`

**Any number of steps in any order** keeps an equilibrium that each of them keeps.

```lean
theorem PhyslibColdAtoms.Simulation.invariant_foldr.{u_1} {α : Type u_1} [MeasurableSpace α]
  {π : MeasureTheory.Measure α} (l : List (ProbabilityTheory.Kernel α α))
  (h : ∀ κ ∈ l, κ.Invariant π) :
  (List.foldr (fun κ η => κ.comp η) ProbabilityTheory.Kernel.id l).Invariant π
```

Hypotheses:

- `h : ∀ κ ∈ l, κ.Invariant π`

### `PhyslibColdAtoms.Simulation.invariant_mix`

A step chosen at random, **with probabilities that do not depend on the state**.

```lean
theorem PhyslibColdAtoms.Simulation.invariant_mix.{u_1, u_2} {α : Type u_1} [MeasurableSpace α]
  {π : MeasureTheory.Measure α} {ι : Type u_2} (s : Finset ι) (p : ι → ENNReal)
  (hp : ∑ i ∈ s, p i = 1) (κ : ι → ProbabilityTheory.Kernel α α) (h : ∀ i ∈ s, (κ i).Invariant π)
  (B : Set α) : MeasurableSet B → ∫⁻ (x : α), ∑ i ∈ s, p i * ((κ i) x) B ∂π = π B
```

Hypotheses:

- `hp : ∑ i ∈ s, p i = 1`
- `h : ∀ i ∈ s, (κ i).Invariant π`
- `MeasurableSet B`

### `PhyslibColdAtoms.Simulation.invariant_piecewise`

**A step chosen by the state is safe if the choice does not change in the step**: `κ` is used
on `s`, `η` outside, and neither leads across.

```lean
theorem PhyslibColdAtoms.Simulation.invariant_piecewise.{u_1} {α : Type u_1} [MeasurableSpace α]
  {π : MeasureTheory.Measure α} {κ η : ProbabilityTheory.Kernel α α}
  [ProbabilityTheory.IsMarkovKernel κ] [ProbabilityTheory.IsMarkovKernel η] {s : Set α}
  [DecidablePred fun x => x ∈ s] (hs : MeasurableSet s) (hκ : κ.IsReversible π)
  (hη : η.IsReversible π) (h1 : ∀ x ∈ s, (κ x) sᶜ = 0) (h2 : ∀ x ∈ sᶜ, (η x) s = 0) :
  (ProbabilityTheory.Kernel.piecewise hs κ η).Invariant π
```

Hypotheses:

- `[ProbabilityTheory.IsMarkovKernel κ]`
- `[ProbabilityTheory.IsMarkovKernel η]`
- `hs : MeasurableSet s`
- `hκ : κ.IsReversible π`
- `hη : η.IsReversible π`
- `h1 : ∀ x ∈ s, (κ x) sᶜ = 0`
- `h2 : ∀ x ∈ sᶜ, (η x) s = 0`

### `PhyslibColdAtoms.Simulation.not_invariant_piecewise`

**It is not safe in general.** Two states, equally likely in equilibrium. "Draw a new state" and
"do nothing" both keep this equilibrium. Drawing a new state only in state `true` does not: the
gas collects in `false`.

```lean
theorem PhyslibColdAtoms.Simulation.not_invariant_piecewise :
  ∃ π κ η,
    MeasureTheory.IsProbabilityMeasure π ∧
      ProbabilityTheory.IsMarkovKernel κ ∧
        ProbabilityTheory.IsMarkovKernel η ∧
          κ.Invariant π ∧ η.Invariant π ∧ ¬(ProbabilityTheory.Kernel.piecewise ⋯ κ η).Invariant π
```
