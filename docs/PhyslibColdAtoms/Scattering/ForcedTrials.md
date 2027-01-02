# Several pairs in a trial, for any lasers that are near ideal and with a force between the atoms

Module `PhyslibColdAtoms.Scattering.ForcedTrials`, source [`PhyslibColdAtoms/Scattering/ForcedTrials.lean`](../../../PhyslibColdAtoms/Scattering/ForcedTrials.lean).

## Overview

`DerivedTrials` gets `S` from the mean counts of whole trials, for pulses that couple the momentum states of the atoms directly. This file does so for any lasers that are near ideal, like the beams of light of `LightAtom`, and with a force between the
atoms of a pair at all times. The detectors see a label of each atom, the rung on which it seems to be. Atoms in other states may have any labels, also those of the two states that count.

## Key results

* `seen` : the counts of an outcome when the detectors only see the labels, `pairLaw_seen` : the chance of an outcome.
* `AtomLasers.keepsWindows` : after long flights the pulses keep the offsets of the atoms.
* `AtomLasers.eventually_seen_near` : the atoms that aren't selected add nothing to the counts.
* `AtomLasers.eventually_trials` : **`S` from whole trials with several pairs.**

## Hypotheses

Those of `ForcedBell`, beams with uniformly continuous profiles, and pairs that are independent of each other, with no force between atoms of different pairs. All pairs meet the same lasers.

## A. What the detectors see

### `PhyslibColdAtoms.Scattering.seen`

**The counts of the outcome `i`, `j` when the detectors see the labels of the atoms**, with the offsets in `D`. The two states of each atom have the labels `0` and `1`, and `r₁`, `r₂` are those of the other states.

```lean
def PhyslibColdAtoms.Scattering.seen {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (r₁ : ρ₁ → ℤ)
  (r₂ : ρ₂ → ℤ)
  (D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3))
  (b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (i j : Fin 2) : ℝ
```

Definition:

```lean
noncomputable def seen (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (D : Set (Both Space3 Space3)) (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) (i j : Fin 2) : ℝ :=
  ∑ s, if rungs r₁ s.1 = (i : ℤ) ∧ rungs r₂ s.2 = (j : ℤ) then countIn D (b s) else 0
```

### `PhyslibColdAtoms.Scattering.seen_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.seen_nonneg {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (r₁ : ρ₁ → ℤ)
  (r₂ : ρ₂ → ℤ)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (i j : Fin 2) : 0 ≤ PhyslibColdAtoms.Scattering.seen r₁ r₂ D b i j
```

### `PhyslibColdAtoms.Scattering.pairLaw_seen`

**The chance of an outcome** is what the detectors see of the pair in this outcome over its size.

```lean
theorem PhyslibColdAtoms.Scattering.pairLaw_seen {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (r₁ : ρ₁ → ℤ)
  (r₂ : ρ₂ → ℤ)
  {b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b)
  {E : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  (mE : MeasurableSet E) (i j : Fin 2) :
  (PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ b) (PhyslibColdAtoms.Scattering.rungSet E i j) =
    ENNReal.ofReal
      (PhyslibColdAtoms.Scattering.seen r₁ r₂ (PhyslibColdAtoms.Scattering.bothIn E) b i j /
        PhyslibColdAtoms.Scattering.sizeOf₂ b ^ 2)
```

Hypotheses:

- `hb : 0 < PhyslibColdAtoms.Scattering.sizeOf₂ b`
- `mE : MeasurableSet E`

### `PhyslibColdAtoms.Scattering.rungs_inl`

```lean
theorem PhyslibColdAtoms.Scattering.rungs_inl {ρ : Type} (r : ρ → ℤ) (i : Fin 2) :
  PhyslibColdAtoms.Scattering.rungs r (Sum.inl i) = ↑↑i
```

### `PhyslibColdAtoms.Scattering.count_le_seen`

The detectors see at least the pairs in the two states of each atom.

```lean
theorem PhyslibColdAtoms.Scattering.count_le_seen {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (r₁ : ρ₁ → ℤ)
  (r₂ : ρ₂ → ℤ)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (i j : Fin 2) :
  PhyslibColdAtoms.Scattering.countIn D (b (PhyslibColdAtoms.Scattering.rung₂ (i, j))) ≤
    PhyslibColdAtoms.Scattering.seen r₁ r₂ D b i j
```

### `PhyslibColdAtoms.Scattering.sum_labels_le`

Each pair is seen in one outcome at most.

```lean
theorem PhyslibColdAtoms.Scattering.sum_labels_le (x y : ℤ) {c : ℝ} (hc : 0 ≤ c) :
  (∑ i, ∑ j, if x = ↑↑i ∧ y = ↑↑j then c else 0) ≤ c
```

Hypotheses:

- `hc : 0 ≤ c`

### `PhyslibColdAtoms.Scattering.sum_seen_le`

```lean
theorem PhyslibColdAtoms.Scattering.sum_seen_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (r₁ : ρ₁ → ℤ)
  (r₂ : ρ₂ → ℤ)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∑ i, ∑ j, PhyslibColdAtoms.Scattering.seen r₁ r₂ D b i j ≤
    ∑ s, PhyslibColdAtoms.Scattering.countIn D (b s)
```

### `PhyslibColdAtoms.Scattering.total_seen_sub_le`

**What the detectors see beyond the two states of each atom are pairs in other states.**

```lean
theorem PhyslibColdAtoms.Scattering.total_seen_sub_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (r₁ : ρ₁ → ℤ)
  (r₂ : ρ₂ → ℤ)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  [DecidableEq ρ₁] [DecidableEq ρ₂] (mD : MeasurableSet D)
  (b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  (PhyslibColdAtoms.Scattering.total fun i j =>
      PhyslibColdAtoms.Scattering.seen r₁ r₂ D b i j -
        PhyslibColdAtoms.Scattering.countIn D (b (PhyslibColdAtoms.Scattering.rung₂ (i, j)))) ≤
    PhyslibColdAtoms.Scattering.otherPairs b
```

Hypotheses:

- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.abs_seen_sub_le`

What the detectors see changes by at most the change of all counts.

```lean
theorem PhyslibColdAtoms.Scattering.abs_seen_sub_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] (r₁ : ρ₁ → ℤ)
  (r₂ : ρ₂ → ℤ)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (b b' :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (i j : Fin 2) :
  |PhyslibColdAtoms.Scattering.seen r₁ r₂ D b i j -
        PhyslibColdAtoms.Scattering.seen r₁ r₂ D b' i j| ≤
    ∑ s,
      |PhyslibColdAtoms.Scattering.countIn D (b s) - PhyslibColdAtoms.Scattering.countIn D (b' s)|
```

## B. The atoms that aren't selected

### `PhyslibColdAtoms.Scattering.KeepsWindows.of_close`

Flights that end close to flights that keep the windows keep them too.

```lean
theorem PhyslibColdAtoms.Scattering.KeepsWindows.of_close.{u_1} {ι : Type u_1} [Fintype ι]
  {start y y' :
    ℕ →
      ι →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.KeepsWindows start fun n z => z = y' n)
  (near :
    Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (y n - y' n)) Filter.atTop
      (nhds 0)) :
  PhyslibColdAtoms.Scattering.KeepsWindows start fun n z => z = y n
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.KeepsWindows start fun n z => z = y' n`
- `near : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.sizeOf₂ (y n - y' n)) Filter.atTop (nhds 0)`

### `PhyslibColdAtoms.Scattering.AtomLasers.Uniform`

The beams of the lasers `c` have uniformly continuous profiles.

```lean
structure PhyslibColdAtoms.Scattering.AtomLasers.Uniform {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ C : Type} [Fintype ρ] {B : ℝ} (k : PhyslibColdAtoms.Scattering.AtomLasers A ρ C B) (c : C) :
  Prop
```

Definition:

```lean
structure AtomLasers.Uniform {A : FlyingAtom} {ρ C : Type} [Fintype ρ] {B : ℝ} (k : AtomLasers A ρ C B) (c : C) : Prop where
  mirror : ∀ i j, UniformContinuous ((k.mirror c).profile i j)
  split : ∀ φ i j, UniformContinuous ((k.split c φ).profile i j)
```

### `PhyslibColdAtoms.Scattering.AtomLasers.keepsWindows`

**After long flights the pulses keep the offsets of the atoms.**

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.keepsWindows {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type}
  {B₁ B₂ : ℝ} {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂} {c₁ : C₁} {c₂ : C₂} {σ ρ₀ ρ' : ℝ}
  (u₁ : k₁.Uniform c₁) (u₂ : k₂.Uniform c₂) (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) (φ₁ φ₂ : ℝ)
  {start :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {N : ℝ} (N0 : 0 < N)
  (hN : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.Scattering.sizeOf₂ (start n) ≤ N) :
  PhyslibColdAtoms.Scattering.KeepsWindows start fun n y =>
    ∃ a b, k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ a b ∧ a 0 = start n ∧ b ρ' = y
```

Hypotheses:

- `u₁ : k₁.Uniform c₁`
- `u₂ : k₂.Uniform c₂`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `N0 : 0 < N`
- `hN : ∀ᶠ (n : ℕ) in Filter.atTop, PhyslibColdAtoms.Scattering.sizeOf₂ (start n) ≤ N`

### `PhyslibColdAtoms.Scattering.sum_abs_countIn_sub_le`

**Two pairs whose difference has few counts in `D` have close counts there.**

```lean
theorem PhyslibColdAtoms.Scattering.sum_abs_countIn_sub_le.{u_1}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {ι : Type u_1} [Fintype ι] (mD : MeasurableSet D)
  (x y :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {e : ℝ} (e0 : 0 ≤ e) (h : ∑ j, PhyslibColdAtoms.Scattering.countIn D ((x - y) j) ≤ e ^ 2) :
  ∑ j, |PhyslibColdAtoms.Scattering.countIn D (x j) - PhyslibColdAtoms.Scattering.countIn D (y j)| ≤
    e * (e + 2 * PhyslibColdAtoms.Scattering.sizeOf₂ y)
```

Hypotheses:

- `mD : MeasurableSet D`
- `e0 : 0 ≤ e`
- `h : ∑ j, PhyslibColdAtoms.Scattering.countIn D ((x - y) j) ≤ e ^ 2`

### `PhyslibColdAtoms.Scattering.sum_countIn_add_le`

The counts of a sum of two parts.

```lean
theorem PhyslibColdAtoms.Scattering.sum_countIn_add_le.{u_1}
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {ι : Type u_1} [Fintype ι] (mD : MeasurableSet D)
  (x y :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {e e' : ℝ} (e0 : 0 ≤ e) (hx : ∑ j, PhyslibColdAtoms.Scattering.countIn D (x j) ≤ e ^ 2)
  (hy : PhyslibColdAtoms.Scattering.sizeOf₂ y ≤ e') :
  ∑ j, PhyslibColdAtoms.Scattering.countIn D ((x + y) j) ≤ (e + e') ^ 2
```

Hypotheses:

- `mD : MeasurableSet D`
- `e0 : 0 ≤ e`
- `hx : ∑ j, PhyslibColdAtoms.Scattering.countIn D (x j) ≤ e ^ 2`
- `hy : PhyslibColdAtoms.Scattering.sizeOf₂ y ≤ e'`

### `PhyslibColdAtoms.Scattering.KeepsWindows.mono`

```lean
theorem PhyslibColdAtoms.Scattering.KeepsWindows.mono.{u_1} {ι : Type u_1} [Fintype ι]
  {start :
    ℕ →
      ι →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {P P' :
    ℕ →
      (ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))) →
        Prop}
  (h : PhyslibColdAtoms.Scattering.KeepsWindows start P)
  (le :
    ∀ (n : ℕ)
      (y :
        ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))),
      P' n y → P n y) :
  PhyslibColdAtoms.Scattering.KeepsWindows start P'
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.KeepsWindows start P`
- `le : ∀ (n : ℕ) (y : ι → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))), P' n y → P n y`

## C. The whole pair with the force

### `PhyslibColdAtoms.Scattering.PairStart`

**How the pairs start.** The whole pair is `χ n` at the start of the pulses, in the two states of each atom. It settles to `h`, long after the collision. Its selected part is `ψ n`, which settles to `f` with offsets in `bothIn E`, and the
rest settles outside the closed set `bothIn k`.

```lean
structure PhyslibColdAtoms.Scattering.PairStart {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) (t : ℕ → ℝ)
  (E k : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3))
  (χ ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3)))
  (rest :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3)))
  (h f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (R :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  Prop
```

Definition:

```lean
structure PairStart (A₁ A₂ : FlyingAtom) (t : ℕ → ℝ) (E k : Set (Space3 × Space3)) (χ ψ : ℕ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (rest : ℕ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3))
    (h f : Fin 2 × Fin 2 → Packet (Both Space3 Space3)) (R : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : Prop where
  long : Tendsto t atTop atTop
  measurable : MeasurableSet E
  compact : IsCompact k
  sub : E ⊆ k
  parts : ∀ n, extend (χ n) = extend (ψ n) + rest n
  ends : extend f + R = extend h
  whole : Tendsto (fun n => ‖χ n - freeStart A₁ A₂ (t n) h‖) atTop (𝓝 0)
  selected : Tendsto (fun n => ‖ψ n - freeStart A₁ A₂ (t n) f‖) atTop (𝓝 0)
  inside : ∀ i, ∀ᵐ κ, κ ∉ bothIn E → f i κ = 0
  some : 0 < sizeOf₂ f
  settles : Settles rest R (bothIn k)
```

### `PhyslibColdAtoms.Scattering.AtomLasers.eventually_seen_near`

**The atoms that aren't selected add nothing to the counts** after long flights, also when a force acts between the atoms. `b'` is the end of the selected part alone without the force, and `b` that of the whole pair with it.

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.eventually_seen_near {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type} {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂} {c₁ : C₁} {c₂ : C₂} {σ ρ₀ ρ' : ℝ}
  {t : ℕ → ℝ} {E k : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  {χ ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {rest :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {h f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {R :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (P : PhyslibColdAtoms.Scattering.PairStart A₁ A₂ t E k χ ψ rest h f R)
  (W : PhyslibColdAtoms.Scattering.PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) {α₁ α₂ : ℝ} (a0 : 0 < α₁)
  (kin₁ : ∀ (i : Fin 2 ⊕ ρ₁), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ (k₁.energy i))
  (kin₂ : ∀ (i : Fin 2 ⊕ ρ₂), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ (k₂.energy i))
  (u₁ : k₁.Uniform c₁) (u₂ : k₂.Uniform c₂) (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') {φ₁ φ₂ : ℝ}
  {a' b' a c b :
    ℕ →
      ℝ →
        (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (plain : ∀ (n : ℕ), k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a' n) (b' n))
  (forced : ∀ (n : ℕ), k₁.ForcedFlight k₂ W c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (c n) (b n))
  (h' : ∀ (n : ℕ), a' n 0 = PhyslibColdAtoms.Scattering.extend (ψ n))
  (begins : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (χ n)) {x : ℝ} (x0 : 0 < x) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (i j : Fin 2),
      |PhyslibColdAtoms.Scattering.seen r₁ r₂ (PhyslibColdAtoms.Scattering.bothIn E) (b n ρ') i j -
            PhyslibColdAtoms.Scattering.seen r₁ r₂ (PhyslibColdAtoms.Scattering.bothIn E) (b' n ρ')
              i j| ≤
        x
```

Hypotheses:

- `P : PhyslibColdAtoms.Scattering.PairStart A₁ A₂ t E k χ ψ rest h f R`
- `a0 : 0 < α₁`
- `kin₁ : ∀ (i : Fin 2 ⊕ ρ₁), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ (k₁.energy i)`
- `kin₂ : ∀ (i : Fin 2 ⊕ ρ₂), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ (k₂.energy i)`
- `u₁ : k₁.Uniform c₁`
- `u₂ : k₂.Uniform c₂`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`
- `plain : ∀ (n : ℕ), k₁.Flight k₂ c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a' n) (b' n)`
- `forced : ∀ (n : ℕ), k₁.ForcedFlight k₂ W c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (c n) (b n)`
- `h' : ∀ (n : ℕ), a' n 0 = PhyslibColdAtoms.Scattering.extend (ψ n)`
- `begins : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (χ n)`
- `x0 : 0 < x`

### `PhyslibColdAtoms.Scattering.AtomLasers.eventually_accidental`

**The pulses and the force don't make the accidental coincidences more**, up to as little as we like after long flights.

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.eventually_accidental {ρ₁ ρ₂ : Type} [Fintype ρ₁]
  [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {C₁ C₂ : Type} {B₁ B₂ : ℝ} {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂} {c₁ : C₁} {c₂ : C₂} {σ ρ₀ ρ' : ℝ}
  {t : ℕ → ℝ} {E k : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  {χ ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {rest :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {h f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {R :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (P : PhyslibColdAtoms.Scattering.PairStart A₁ A₂ t E k χ ψ rest h f R)
  (W : PhyslibColdAtoms.Scattering.PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) {α₁ α₂ : ℝ} (a0 : 0 < α₁)
  (kin₁ : ∀ (i : Fin 2 ⊕ ρ₁), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ (k₁.energy i))
  (kin₂ : ∀ (i : Fin 2 ⊕ ρ₂), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ (k₂.energy i))
  (u₁ : k₁.Uniform c₁) (u₂ : k₂.Uniform c₂) (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') {φ₁ φ₂ : ℝ}
  {a c b :
    ℕ →
      ℝ →
        (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (forced : ∀ (n : ℕ), k₁.ForcedFlight k₂ W c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (c n) (b n))
  (begins : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (χ n)) {e : ℝ} (e0 : 0 < e) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    PhyslibColdAtoms.Scattering.accidental (b n ρ') k ≤
      PhyslibColdAtoms.Scattering.accidental (PhyslibColdAtoms.Scattering.extend h) k + e
```

Hypotheses:

- `P : PhyslibColdAtoms.Scattering.PairStart A₁ A₂ t E k χ ψ rest h f R`
- `a0 : 0 < α₁`
- `kin₁ : ∀ (i : Fin 2 ⊕ ρ₁), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ (k₁.energy i)`
- `kin₂ : ∀ (i : Fin 2 ⊕ ρ₂), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ (k₂.energy i)`
- `u₁ : k₁.Uniform c₁`
- `u₂ : k₂.Uniform c₂`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`
- `forced : ∀ (n : ℕ), k₁.ForcedFlight k₂ W c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (c n) (b n)`
- `begins : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (χ n)`
- `e0 : 0 < e`

## D. `S` from whole trials

### `PhyslibColdAtoms.Scattering.AtomLasers.eventually_trials`

**What several pairs in each trial cost**, for lasers that are near ideal and with a force between the atoms of a pair. When `g` times as many pairs of other pairs come as pairs, the accidental coincidences
cost `S` at most `10 g a / p`. Here `p` is the chance that a pair is selected, and `a` the chance that two atoms of different pairs have offsets that fit together, in the closed set `k` of the selected offsets. Both are those before the
pulses. `one` is `S` of the selected part of a single pair without the force.

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.eventually_trials {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {C₁ C₂ : Type} {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ C₁ B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ C₂ B₂} {c₁ : C₁} {c₂ : C₂} {σ ρ₀ ρ' : ℝ}
  {t : ℕ → ℝ} {E k : Set (PhyslibColdAtoms.Scattering.Space3 × PhyslibColdAtoms.Scattering.Space3)}
  {χ ψ :
    ℕ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {rest :
    ℕ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  {h f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  {R :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (P : PhyslibColdAtoms.Scattering.PairStart A₁ A₂ t E k χ ψ rest h f R)
  (W : PhyslibColdAtoms.Scattering.PairForce (Fin 2 ⊕ ρ₁) (Fin 2 ⊕ ρ₂)) {α₁ α₂ : ℝ} (a0 : 0 < α₁)
  (kin₁ : ∀ (i : Fin 2 ⊕ ρ₁), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ (k₁.energy i))
  (kin₂ : ∀ (i : Fin 2 ⊕ ρ₂), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ (k₂.energy i))
  (u₁ : k₁.Uniform c₁) (u₂ : k₂.Uniform c₂) (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') {«δ» : ℝ} (δ0 : 0 < «δ»)
  (δ1 : «δ» ≤ 1 / 5) {z B : ℝ} (N : k₁.Near k₂ (PhyslibColdAtoms.Scattering.bothIn E) σ ρ₀ ρ' z)
  (z0 : 0 ≤ z) (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ') (off : z ^ 2 ≤ «δ» / 60)
  {a₀ a₁ b₀ b₁ : ℝ}
  (one :
    ∀
      {a b :
        ℝ →
          ℝ →
            ℕ →
              ℝ →
                (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
                  ↥(PhyslibColdAtoms.Scattering.Packet
                      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                        PhyslibColdAtoms.Scattering.Space3))},
      (∀ (φ₁ φ₂ : ℝ) (m : ℕ), k₁.Flight k₂ c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) →
        (∀ (φ₁ φ₂ : ℝ) (m : ℕ), a φ₁ φ₂ m 0 = PhyslibColdAtoms.Scattering.extend (ψ m)) →
          ∀ᶠ (m : ℕ) in Filter.atTop,
            ∀ (e : ℝ → ℝ → Fin 2 → Fin 2 → ℝ),
              (∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), 0 ≤ e φ₁ φ₂ i j) →
                (∀ (φ₁ φ₂ : ℝ),
                    PhyslibColdAtoms.Scattering.total (e φ₁ φ₂) ≤
                      PhyslibColdAtoms.Scattering.otherPairs (b φ₁ φ₂ m ρ')) →
                  2 * √2 - «δ» <
                    PhyslibColdAtoms.Scattering.countCHSH
                      (fun φ₁ φ₂ i j =>
                        PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn E)
                            (b φ₁ φ₂ m ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))) +
                          e φ₁ φ₂ i j)
                      a₀ a₁ b₀ b₁)
  {a c b :
    ℝ →
      ℝ →
        ℕ →
          ℝ →
            (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
              ↥(PhyslibColdAtoms.Scattering.Packet
                  (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                    PhyslibColdAtoms.Scattering.Space3))}
  (forced :
    ∀ (φ₁ φ₂ : ℝ) (n : ℕ),
      k₁.ForcedFlight k₂ W c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ n) (c φ₁ φ₂ n) (b φ₁ φ₂ n))
  (begins : ∀ (φ₁ φ₂ : ℝ) (n : ℕ), a φ₁ φ₂ n 0 = PhyslibColdAtoms.Scattering.extend (χ n)) {ε g : ℝ}
  (ε0 : 0 < ε) (g0 : 0 ≤ g) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (ρ : MeasureTheory.Measure ℕ),
      PhyslibColdAtoms.Scattering.meanPairs ρ ≠ 0 →
        PhyslibColdAtoms.Scattering.meanPairs ρ ≠ ⊤ →
          PhyslibColdAtoms.Scattering.meanOthers ρ ≤
              ENNReal.ofReal g * PhyslibColdAtoms.Scattering.meanPairs ρ →
            ∀ (e₁ e₂ : ENNReal),
              e₁ ≠ 0 →
                e₁ ≠ ⊤ →
                  e₂ ≠ 0 →
                    e₂ ≠ ⊤ →
                      2 * √2 - «δ» - ε -
                          10 * g *
                              PhyslibColdAtoms.Scattering.accidental
                                (PhyslibColdAtoms.Scattering.extend h) k /
                            (PhyslibColdAtoms.Scattering.sizeOf₂ f ^ 2 *
                              PhyslibColdAtoms.Scattering.sizeOf₂
                                  (PhyslibColdAtoms.Scattering.extend h) ^
                                2) <
                        PhyslibColdAtoms.Scattering.trialS (MeasureTheory.Measure.dirac ()) ρ e₁ e₂
                          (fun φ₁ φ₂ x => PhyslibColdAtoms.Scattering.pairLaw r₁ r₂ (b φ₁ φ₂ n ρ'))
                          (PhyslibColdAtoms.Scattering.rungSet E) a₀ a₁ b₀ b₁
```

Hypotheses:

- `P : PhyslibColdAtoms.Scattering.PairStart A₁ A₂ t E k χ ψ rest h f R`
- `a0 : 0 < α₁`
- `kin₁ : ∀ (i : Fin 2 ⊕ ρ₁), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₁ (k₁.energy i)`
- `kin₂ : ∀ (i : Fin 2 ⊕ ρ₂), PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ α₂ (k₂.energy i)`
- `u₁ : k₁.Uniform c₁`
- `u₂ : k₂.Uniform c₂`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`
- `δ0 : 0 < «δ»`
- `δ1 : «δ» ≤ 1 / 5`
- `N : k₁.Near k₂ (PhyslibColdAtoms.Scattering.bothIn E) σ ρ₀ ρ' z`
- `z0 : 0 ≤ z`
- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `off : z ^ 2 ≤ «δ» / 60`
- `one : ∀ {a b : ℝ → ℝ → ℕ → ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))}, (∀ (φ₁ φ₂ : ℝ) (m : ℕ), k₁.Flight k₂ c₁ c₂ (t m) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ m) (b φ₁ φ₂ m)) → (∀ (φ₁ φ₂ : ℝ) (m : ℕ), a φ₁ φ₂ m 0 = PhyslibColdAtoms.Scattering.extend (ψ m)) → ∀ᶠ (m : ℕ) in Filter.atTop, ∀ (e : ℝ → ℝ → Fin 2 → Fin 2 → ℝ), (∀ (φ₁ φ₂ : ℝ) (i j : Fin 2), 0 ≤ e φ₁ φ₂ i j) → (∀ (φ₁ φ₂ : ℝ), PhyslibColdAtoms.Scattering.total (e φ₁ φ₂) ≤ PhyslibColdAtoms.Scattering.otherPairs (b φ₁ φ₂ m ρ')) → 2 * √2 - «δ» < PhyslibColdAtoms.Scattering.countCHSH (fun φ₁ φ₂ i j => PhyslibColdAtoms.Scattering.countIn (PhyslibColdAtoms.Scattering.bothIn E) (b φ₁ φ₂ m ρ' (PhyslibColdAtoms.Scattering.rung₂ (i, j))) + e φ₁ φ₂ i j) a₀ a₁ b₀ b₁`
- `forced : ∀ (φ₁ φ₂ : ℝ) (n : ℕ), k₁.ForcedFlight k₂ W c₁ c₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a φ₁ φ₂ n) (c φ₁ φ₂ n) (b φ₁ φ₂ n)`
- `begins : ∀ (φ₁ φ₂ : ℝ) (n : ℕ), a φ₁ φ₂ n 0 = PhyslibColdAtoms.Scattering.extend (χ n)`
- `ε0 : 0 < ε`
- `g0 : 0 ≤ g`
