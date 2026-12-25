# The equation of motion in the beams has exactly one solution for each start

Module `PhyslibColdAtoms.Scattering.PulseSolutions`, source [`PhyslibColdAtoms/Scattering/PulseSolutions.lean`](../../../PhyslibColdAtoms/Scattering/PulseSolutions.lean).

## Overview

The lasers are switched on and off, so the right side of the equation of motion jumps in time. Between two switches it changes continuously on each wave, and the solutions on short times join up.

## Key results

* `Lasers.Moves.unique` : **two solutions with the same start are equal**, by Grönwall's lemma.
* `Lasers.Switched` : functions of time that are continuous up to switches.
* `Lasers.solvable` : **every start has a solution**, by Picard's theorem on short times.
* `exists_pairFlight`, `PairFlight.unique` : every pair has exactly one flight through its two pulses.

## Hypotheses

Those of `Lasers.Regular`. For the pair, the strengths of the beams are bounded.

## A. No other solution

### `PhyslibColdAtoms.Scattering.Lasers.Moves.unique`

**Two solutions with the same start are equal.**

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Moves.unique.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B)
  (hA : 0 ≤ A) {T s₀ s₁ : ℝ} {a b : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (ha : L.Moves T s₀ s₁ a) (hb : L.Moves T s₀ s₁ b) (h : a s₀ = b s₀) (s : ℝ) :
  s ∈ Set.Icc s₀ s₁ → a s = b s
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `ha : L.Moves T s₀ s₁ a`
- `hb : L.Moves T s₀ s₁ b`
- `h : a s₀ = b s₀`
- `s ∈ Set.Icc s₀ s₁`

## B. A solution on a short time

### `PhyslibColdAtoms.Scattering.Lasers.Solvable`

Every start has a solution.

```lean
def PhyslibColdAtoms.Scattering.Lasers.Solvable.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (L : PhyslibColdAtoms.Scattering.Lasers ι S) (T s₀ s₁ : ℝ) : Prop
```

Definition:

```lean
def Solvable (L : Lasers ι S) (T s₀ s₁ : ℝ) : Prop := ∀ x, ∃ a, L.Moves T s₀ s₁ a ∧ a s₀ = x
```

### `PhyslibColdAtoms.Scattering.Lasers.solvable_self`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.solvable_self.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} (T s : ℝ) : L.Solvable T s s
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.Lasers.Solvable.trans`

Solutions on two times, one after the other, are one solution.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Solvable.trans.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {T s₀ s₁ s₂ : ℝ} (h01 : s₀ ≤ s₁)
  (h12 : s₁ ≤ s₂) (h : L.Solvable T s₀ s₁) (h' : L.Solvable T s₁ s₂) : L.Solvable T s₀ s₂
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h01 : s₀ ≤ s₁`
- `h12 : s₁ ≤ s₂`
- `h : L.Solvable T s₀ s₁`
- `h' : L.Solvable T s₁ s₂`

### `PhyslibColdAtoms.Scattering.Lasers.continuous_push`

The push changes continuously in time, for strengths that do.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.continuous_push.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B)
  (cs : ∀ (i j : ι), Continuous (L.strength i j)) (T : ℝ)
  (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) : Continuous fun s => L.push T s x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `cs : ∀ (i j : ι), Continuous (L.strength i j)`

### `PhyslibColdAtoms.Scattering.Lasers.solvable_short`

**A solution on a short time**, for strengths that are continuous during that time.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.solvable_short.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B)
  (hA : 0 ≤ A) (cs : ∀ (i j : ι), Continuous (L.strength i j)) (T : ℝ) {s₀ s₁ : ℝ} (h : s₀ ≤ s₁)
  (hs : ↑(Fintype.card ι) * (A * B) * (s₁ - s₀) ≤ 1 / 2) : L.Solvable T s₀ s₁
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `cs : ∀ (i j : ι), Continuous (L.strength i j)`
- `h : s₀ ≤ s₁`
- `hs : ↑(Fintype.card ι) * (A * B) * (s₁ - s₀) ≤ 1 / 2`

## C. Lasers that are switched on and off

### `PhyslibColdAtoms.Scattering.Lasers.Switched`

A function of time that is continuous up to switches: just after and just before each time it agrees with a continuous one.

```lean
def PhyslibColdAtoms.Scattering.Lasers.Switched.{u_3} {V : Type u_3} [TopologicalSpace V] (f : ℝ → V) :
  Prop
```

Definition:

```lean
def Switched {V : Type*} [TopologicalSpace V] (f : ℝ → V) : Prop :=
  ∀ s, (∃ ε > 0, ∃ g, Continuous g ∧ EqOn f g (Ico s (s + ε))) ∧ ∃ ε > 0, ∃ g, Continuous g ∧ EqOn f g (Ico (s - ε) s)
```

### `PhyslibColdAtoms.Scattering.Lasers.Switched.map`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Switched.map.{u_3, u_4} {V : Type u_3} {V' : Type u_4}
  [TopologicalSpace V] [TopologicalSpace V'] {f : ℝ → V}
  (h : PhyslibColdAtoms.Scattering.Lasers.Switched f) {u : V → V'} (hu : Continuous u) :
  PhyslibColdAtoms.Scattering.Lasers.Switched fun s => u (f s)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Lasers.Switched f`
- `hu : Continuous u`

### `PhyslibColdAtoms.Scattering.Lasers.Switched.prodMk`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Switched.prodMk.{u_3, u_4} {V : Type u_3} {V' : Type u_4}
  [TopologicalSpace V] [TopologicalSpace V'] {f : ℝ → V} {f' : ℝ → V'}
  (h : PhyslibColdAtoms.Scattering.Lasers.Switched f)
  (h' : PhyslibColdAtoms.Scattering.Lasers.Switched f') :
  PhyslibColdAtoms.Scattering.Lasers.Switched fun s => (f s, f' s)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Lasers.Switched f`
- `h' : PhyslibColdAtoms.Scattering.Lasers.Switched f'`

### `PhyslibColdAtoms.Scattering.Lasers.switched_cut`

A pulse from the time `c` to the time `d` is switched on once and off once.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.switched_cut {p : ℝ → ℝ} (hp : Continuous p) (c d : ℝ) :
  PhyslibColdAtoms.Scattering.Lasers.Switched fun s => if s ∈ Set.Ico c d then p s else 0
```

Hypotheses:

- `hp : Continuous p`

### `PhyslibColdAtoms.Scattering.Lasers.solvable_between`

Between two switches there are solutions on short times.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.solvable_between.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B) (T : ℝ)
  {c d : ℝ} (hcd : c ≤ d) {g : ℝ → ι → ι → ℂ} (cg : Continuous g)
  (eg : Set.EqOn (fun s i j => L.strength i j s) g (Set.Ico c d)) :
  ∃ ε > 0, ∀ (a b : ℝ), c ≤ a → a ≤ b → b ≤ d → b - a ≤ ε → L.Solvable T a b
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hcd : c ≤ d`
- `cg : Continuous g`
- `eg : Set.EqOn (fun s i j => L.strength i j s) g (Set.Ico c d)`

### `PhyslibColdAtoms.Scattering.Lasers.solvable`

**Every start has a solution**, for lasers that are switched on and off any number of times.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.solvable.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B)
  (hs : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L.strength i j s) (T : ℝ)
  {s₀ s₁ : ℝ} (h : s₀ ≤ s₁) : L.Solvable T s₀ s₁
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hs : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L.strength i j s`
- `h : s₀ ≤ s₁`

## D. The two atoms of a pair

### `PhyslibColdAtoms.Scattering.switched_beam`

```lean
theorem PhyslibColdAtoms.Scattering.switched_beam.{u_3} {S' : Type u_3} (energy : Fin 2 → S' → ℝ)
  (P : PhyslibQuantumMechanics.Bragg.PulseShape) (s₀ : ℝ) (g : S' → ℝ) (φ : ℝ) :
  PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j =>
    (PhyslibColdAtoms.Scattering.beam energy P s₀ g φ).strength i j s
```

### `PhyslibColdAtoms.Scattering.switched_pair`

```lean
theorem PhyslibColdAtoms.Scattering.switched_pair.{u_3, u_4, u_5, u_6} {S₁ : Type u_3} {S₂ : Type u_4}
  {ι₁ : Type u_5} {ι₂ : Type u_6} [DecidableEq ι₁] [DecidableEq ι₂]
  {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂}
  (h₁ : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L₁.strength i j s)
  (h₂ : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L₂.strength i j s) :
  PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j =>
    (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).strength i j s
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L₁.strength i j s`
- `h₂ : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L₂.strength i j s`

### `PhyslibColdAtoms.Scattering.pair_regular`

The lasers of a pair are regular.

```lean
theorem PhyslibColdAtoms.Scattering.pair_regular (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) {B : ℝ}
  (hB :
    ∀ (κ : PhyslibColdAtoms.Scattering.Space3),
      A₁.mirrorBeam.strength κ ≤ B ∧
        A₁.splitBeam.strength κ ≤ B ∧ A₂.mirrorBeam.strength κ ≤ B ∧ A₂.splitBeam.strength κ ≤ B)
  (φ₁ φ₂ : ℝ) :
  ∃ C,
    0 ≤ C ∧
      (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).Regular C B ∧
        (PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).Regular C B
```

Hypotheses:

- `hB : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A₁.mirrorBeam.strength κ ≤ B ∧ A₁.splitBeam.strength κ ≤ B ∧ A₂.mirrorBeam.strength κ ≤ B ∧ A₂.splitBeam.strength κ ≤ B`

### `PhyslibColdAtoms.Scattering.exists_pairFlight`

**Every pair has a flight through the beams**, for any amplitudes at the start of the mirror pulses.

```lean
theorem PhyslibColdAtoms.Scattering.exists_pairFlight (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  {B : ℝ}
  (hB :
    ∀ (κ : PhyslibColdAtoms.Scattering.Space3),
      A₁.mirrorBeam.strength κ ≤ B ∧
        A₁.splitBeam.strength κ ≤ B ∧ A₂.mirrorBeam.strength κ ≤ B ∧ A₂.splitBeam.strength κ ≤ B)
  (t : ℝ) {σ ρ₀ ρ₁ : ℝ} (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁) (φ₁ φ₂ : ℝ)
  (x :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∃ a b, PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ₁ φ₁ φ₂ a b ∧ a 0 = x
```

Hypotheses:

- `hB : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A₁.mirrorBeam.strength κ ≤ B ∧ A₁.splitBeam.strength κ ≤ B ∧ A₂.mirrorBeam.strength κ ≤ B ∧ A₂.splitBeam.strength κ ≤ B`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ₁`

### `PhyslibColdAtoms.Scattering.PairFlight.unique`

**It has only one**: the amplitudes at the start fix the amplitudes at all times of the pulses.

```lean
theorem PhyslibColdAtoms.Scattering.PairFlight.unique {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {B : ℝ}
  (hB :
    ∀ (κ : PhyslibColdAtoms.Scattering.Space3),
      A₁.mirrorBeam.strength κ ≤ B ∧
        A₁.splitBeam.strength κ ≤ B ∧ A₂.mirrorBeam.strength κ ≤ B ∧ A₂.splitBeam.strength κ ≤ B)
  {t σ ρ₀ ρ₁ φ₁ φ₂ : ℝ} (hσ : 0 ≤ σ)
  {a b a' b' :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ₁ φ₁ φ₂ a b)
  (h' : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ₁ φ₁ φ₂ a' b') (h0 : a 0 = a' 0) :
  (∀ s ∈ Set.Icc 0 σ, a s = a' s) ∧ ∀ s ∈ Set.Icc ρ₀ ρ₁, b s = b' s
```

Hypotheses:

- `hB : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A₁.mirrorBeam.strength κ ≤ B ∧ A₁.splitBeam.strength κ ≤ B ∧ A₂.mirrorBeam.strength κ ≤ B ∧ A₂.splitBeam.strength κ ≤ B`
- `hσ : 0 ≤ σ`
- `h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ₁ φ₁ φ₂ a b`
- `h' : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ₁ φ₁ φ₂ a' b'`
- `h0 : a 0 = a' 0`
