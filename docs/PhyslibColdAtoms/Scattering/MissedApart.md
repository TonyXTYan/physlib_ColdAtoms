# What a mirror pulse misses ends up apart from the rest

Module `PhyslibColdAtoms.Scattering.MissedApart`, source [`PhyslibColdAtoms/Scattering/MissedApart.lean`](../../../PhyslibColdAtoms/Scattering/MissedApart.lean).

## Overview

A mirror pulse doesn't move all of an atom to the other path. This file proves from the equation of motion that the parts of an atom that took different paths are at different
places at the second pulse, and that parts at different places don't interfere in any count of atoms.

## Key results

* `norm_interference_le` : **how fast the interference falls**. For two parts whose places differ by `w` per time, the interference after the time `t` is at most
  `½ ∫ ‖F(κ) - F(κ - (π/(t‖w‖²)) w)‖ dκ`, where `F` is the product of the two amplitudes. For smooth amplitudes this falls like `1/t`.
* `countIn` : the number of atoms with momenta in a set.
* `tendsto_countIn_parts` : the counts of parts at different places add up.
* `Lasers.Flies` : the velocities that belong to the energies.
* `tendsto_two_pulses` : the state after two pulses, a sum over the paths.
* `tendsto_count_places` : **the count after two pulses is a sum over the places**. Only the paths that meet at the same place interfere.

## Hypotheses

Two pulses, at about the times `t` and `2t` after the collision. The atoms fly freely before and between them. Two energies at different places differ by an affine function of the momentum that isn't
constant, as for kinetic energies.

## A. Parts at different places don't interfere

### `PhyslibColdAtoms.Scattering.ph_eq_fourierChar`

A phase in the form of Mathlib's Fourier transform.

```lean
theorem PhyslibColdAtoms.Scattering.ph_eq_fourierChar.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] (t e : ℝ) (w κ : S) :
  PhyslibQuantumMechanics.Bragg.ph (t * (inner ℝ κ w + e)) =
    PhyslibQuantumMechanics.Bragg.ph (t * e) *
      ↑(Real.fourierChar (-inner ℝ κ (-(t / (2 * Real.pi)) • w)))
```

### `PhyslibColdAtoms.Scattering.norm_interference_le`

**How much two parts of an atom still interfere.** Their phases differ by `t(⟨κ, w⟩ + e)`, since they fly apart with the velocity `w`. What is left of their
interference, summed over the momenta, is at most half of how much the product of their amplitudes changes when `κ` moves by `π/(t|w|)` along `w`. For smooth
amplitudes this falls as `1/t`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_interference_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {F : S → ℂ}
  (hF : MeasureTheory.Integrable F MeasureTheory.volume) {w : S} (hw : w ≠ 0) (e : ℝ) {t : ℝ}
  (ht : 0 < t) :
  ‖∫ (κ : S), PhyslibQuantumMechanics.Bragg.ph (t * (inner ℝ κ w + e)) * F κ‖ ≤
    1 / 2 * ∫ (κ : S), ‖F κ - F (κ - (Real.pi / (t * ‖w‖ ^ 2)) • w)‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hF : MeasureTheory.Integrable F MeasureTheory.volume`
- `hw : w ≠ 0`
- `ht : 0 < t`

### `PhyslibColdAtoms.Scattering.tendsto_interference`

**Parts that fly apart stop interfering**, for all square-integrable amplitudes.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_interference.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (F : S → ℂ)
  {w : S} (hw : w ≠ 0) (e : ℝ) {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop) :
  Filter.Tendsto
    (fun n => ∫ (κ : S), PhyslibQuantumMechanics.Bragg.ph (t n * (inner ℝ κ w + e)) * F κ)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hw : w ≠ 0`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`

### `PhyslibColdAtoms.Scattering.countIn`

The number of atoms in the state of the packet `f` with a momentum in `D`.

```lean
def PhyslibColdAtoms.Scattering.countIn.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (D : Set S)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) : ℝ
```

Definition:

```lean
noncomputable def countIn (D : Set S) (f : Packet S) : ℝ := ∫ κ in D, ‖f κ‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.countIn_eq`

```lean
theorem PhyslibColdAtoms.Scattering.countIn_eq.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
  (mD : MeasurableSet D) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.countIn D f =
    ‖(PhyslibColdAtoms.Scattering.mult (D.indicator fun x => 1)) f‖ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.tendsto_countIn`

Packets that come close to each other have close counts.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_countIn.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
  (mD : MeasurableSet D) {f g : ℕ → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h : Filter.Tendsto (fun n => ‖f n - g n‖) Filter.atTop (nhds 0)) {c : ℝ}
  (hg :
    Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.countIn D (g n)) Filter.atTop (nhds c)) :
  Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.countIn D (f n)) Filter.atTop (nhds c)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mD : MeasurableSet D`
- `h : Filter.Tendsto (fun n => ‖f n - g n‖) Filter.atTop (nhds 0)`
- `hg : Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.countIn D (g n)) Filter.atTop (nhds c)`

### `PhyslibColdAtoms.Scattering.tendsto_countIn_parts`

**The parts of an atom at different places are counted one by one.** Each part `l` has the phase `e^{-itθ_l}`, and any two of these phases turn against each other
from one momentum to the next. Then the numbers of atoms of all parts add up in the end.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_countIn_parts.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {Λ : Type u_2}
  [Fintype Λ] {θ : Λ → S → ℝ} (mθ : ∀ (l : Λ), Measurable (θ l))
  (h : ∀ (l l' : Λ), l ≠ l' → ∃ w, w ≠ 0 ∧ ∃ e, ∀ (κ : S), θ l κ - θ l' κ = inner ℝ κ w + e)
  (H : Λ → ↥(PhyslibColdAtoms.Scattering.Packet S)) {D : Set S} (mD : MeasurableSet D) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) :
  Filter.Tendsto
    (fun n =>
      PhyslibColdAtoms.Scattering.countIn D
        (∑ l,
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph (-(t n * θ l κ)))
            (H l)))
    Filter.atTop (nhds (∑ l, PhyslibColdAtoms.Scattering.countIn D (H l)))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mθ : ∀ (l : Λ), Measurable (θ l)`
- `h : ∀ (l l' : Λ), l ≠ l' → ∃ w, w ≠ 0 ∧ ∃ e, ∀ (κ : S), θ l κ - θ l' κ = inner ℝ κ w + e`
- `mD : MeasurableSet D`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`

## B. Two pulses with a long flight between them

### `PhyslibColdAtoms.Scattering.Lasers.Flies`

**The velocities of an atom** in its states: the slope of the energy. The energy is the kinetic one, so it has no third order.

```lean
structure PhyslibColdAtoms.Scattering.Lasers.Flies.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] {ι : Type u_2}
  (L : PhyslibColdAtoms.Scattering.Lasers ι S) (v : ι → S → S) : Prop
```

Definition:

```lean
structure Lasers.Flies (L : Lasers ι S) (v : ι → S → S) : Prop where
  meas : ∀ i, Measurable (v i)
  slope : ∃ R : ι → S → ℝ, ∀ i η κ (ε : ℝ), L.energy i κ - L.energy i (κ - ε • η) = ε * ⟪η, v i κ⟫_ℝ - ε ^ 2 * R i η
```

### `PhyslibColdAtoms.Scattering.Lasers.Flies.tendsto`

What a free flight does to the places.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Flies.tendsto.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [MeasurableSpace S] {ι : Type u_2}
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {v : ι → S → S} (h : L.Flies v) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) (i : ι) (η κ : S) {c : ℝ} (hc : 0 < c) :
  Filter.Tendsto (fun n => t n * L.energy i κ - t n * L.energy i (κ - (c * t n)⁻¹ • η)) Filter.atTop
    (nhds (c⁻¹ * inner ℝ η (v i κ)))
```

Hypotheses:

- `h : L.Flies v`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.turned_single`

An amplitude in one state only.

```lean
theorem PhyslibColdAtoms.Scattering.turned_single.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] [DecidableEq ι] (W : S → Matrix ι ι ℂ) (j : ι)
  (x : ↥(PhyslibColdAtoms.Scattering.Packet S)) (i : ι) :
  PhyslibColdAtoms.Scattering.turned W (Pi.single j x) i =
    (PhyslibColdAtoms.Scattering.mult fun κ => W κ i j) x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.turned_one`

```lean
theorem PhyslibColdAtoms.Scattering.turned_one.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] [DecidableEq ι] (F : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.turned (fun x => 1) F = F
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.pathPart`

**The part of an atom** that starts in the state `c.1`, is in the state `c.2` between the two pulses, and ends in the state `i`. `W` is the first pulse at the place of
an atom that starts in a state, and `W'` the second pulse at the place of the pair of states.

```lean
def PhyslibColdAtoms.Scattering.pathPart.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  (W : ι → S → Matrix ι ι ℂ) (W' : ι × ι → S → Matrix ι ι ℂ)
  (f : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) (i : ι) (c : ι × ι) :
  ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def pathPart (W : ι → S → Matrix ι ι ℂ) (W' : ι × ι → S → Matrix ι ι ℂ) (f : ι → Packet S) (i : ι) (c : ι × ι) : Packet S :=
  mult (fun κ => W' c κ i c.2) (mult (fun κ => W c.1 κ c.2 c.1) (f c.1))
```

### `PhyslibColdAtoms.Scattering.tendsto_between`

**An atom between two pulses with a long flight before each of them.** It splits up into parts, one for each start `c.1` and each state `c.2` between the pulses, and each part has a place of its own.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_between.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] [DecidableEq ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hA : 0 ≤ A)
  (hL : L.Regular A B) {v : ι → S → S} (fly : L.Flies v) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
  {W : ι → ℝ → S → Matrix ι ι ℂ} (hW : ∀ (j : ι), L.Turns (v j) s₀ s₁ (W j))
  (W0 : ∀ (j : ι) (κ : S), W j s₀ κ = 1) (f : ι → ↥(PhyslibColdAtoms.Scattering.Packet S))
  {a : ℕ → ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (ha : ∀ (n : ℕ), L.Moves (t n) s₀ s₁ (a n))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a n s₀ - fun i =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ)))
              (f i)‖)
      Filter.atTop (nhds 0))
  {b : ℕ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (flight :
    ∀ (n : ℕ) (i : ι),
      b n i =
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ)))
          (a n s₁ i)) :
  Filter.Tendsto
    (fun n =>
      ‖b n -
          PhyslibColdAtoms.Scattering.branchSum (fun c κ => t n * (L.energy c.1 κ + L.energy c.2 κ))
            fun c =>
            Pi.single c.2 ((PhyslibColdAtoms.Scattering.mult fun κ => W c.1 s₁ κ c.2 c.1) (f c.1))‖)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hA : 0 ≤ A`
- `hL : L.Regular A B`
- `fly : L.Flies v`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hs : s₀ ≤ s₁`
- `hW : ∀ (j : ι), L.Turns (v j) s₀ s₁ (W j)`
- `W0 : ∀ (j : ι) (κ : S), W j s₀ κ = 1`
- `ha : ∀ (n : ℕ), L.Moves (t n) s₀ s₁ (a n)`
- `start : Filter.Tendsto (fun n => ‖a n s₀ - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ))) (f i)‖) Filter.atTop (nhds 0)`
- `flight : ∀ (n : ℕ) (i : ι), b n i = (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ))) (a n s₁ i)`

### `PhyslibColdAtoms.Scattering.eventually_two_pulses`

**An atom during the second of two pulses with a long flight before each of them**, at all times of the pulse at once. The first pulse `L` comes at the time `t` after the collision, the second one `L'` at the time `2t`,
and both have a profile. The atom splits up into parts, one for each way through the states. The first pulse acts on a part with the strength at the place `v_j` of its start
`j`, and the second one with the strength at the place `(v_j + v_k)/2` of its mean velocity.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_two_pulses.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] [DecidableEq ι] {L L' : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hA : 0 ≤ A)
  (hL : L.Regular A B) (hL' : L'.Regular A B) {v : ι → S → S} (fly : L.Flies v) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) {s₀ s₁ r₀ r₁ : ℝ} (hs : s₀ ≤ s₁)
  {W : ι → ℝ → S → Matrix ι ι ℂ} (hW : ∀ (j : ι), L.Turns (v j) s₀ s₁ (W j))
  (W0 : ∀ (j : ι) (κ : S), W j s₀ κ = 1) {W' : ι × ι → ℝ → S → Matrix ι ι ℂ}
  (hW' : ∀ (c : ι × ι), L'.Turns (fun κ => (1 / 2) • (v c.1 κ + v c.2 κ)) r₀ r₁ (W' c))
  (W0' : ∀ (c : ι × ι) (κ : S), W' c r₀ κ = 1) (f : ι → ↥(PhyslibColdAtoms.Scattering.Packet S))
  {a b : ℕ → ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (ha : ∀ (n : ℕ), L.Moves (t n) s₀ s₁ (a n))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a n s₀ - fun i =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ)))
              (f i)‖)
      Filter.atTop (nhds 0))
  (hb : ∀ (n : ℕ), L'.Moves (2 * t n) r₀ r₁ (b n))
  (flight :
    ∀ (n : ℕ) (i : ι),
      b n r₀ i =
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ)))
          (a n s₁ i))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ r ∈ Set.Icc r₀ r₁,
      ‖b n r - fun i =>
            ∑ c,
              (PhyslibColdAtoms.Scattering.mult fun κ =>
                  PhyslibQuantumMechanics.Bragg.ph (-(t n * (L.energy c.1 κ + L.energy c.2 κ))))
                (PhyslibColdAtoms.Scattering.pathPart (fun j => W j s₁) (fun c => W' c r) f i c)‖ <
        ε
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hA : 0 ≤ A`
- `hL : L.Regular A B`
- `hL' : L'.Regular A B`
- `fly : L.Flies v`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hs : s₀ ≤ s₁`
- `hW : ∀ (j : ι), L.Turns (v j) s₀ s₁ (W j)`
- `W0 : ∀ (j : ι) (κ : S), W j s₀ κ = 1`
- `hW' : ∀ (c : ι × ι), L'.Turns (fun κ => (1 / 2) • (v c.1 κ + v c.2 κ)) r₀ r₁ (W' c)`
- `W0' : ∀ (c : ι × ι) (κ : S), W' c r₀ κ = 1`
- `ha : ∀ (n : ℕ), L.Moves (t n) s₀ s₁ (a n)`
- `start : Filter.Tendsto (fun n => ‖a n s₀ - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ))) (f i)‖) Filter.atTop (nhds 0)`
- `hb : ∀ (n : ℕ), L'.Moves (2 * t n) r₀ r₁ (b n)`
- `flight : ∀ (n : ℕ) (i : ι), b n r₀ i = (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ))) (a n s₁ i)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.tendsto_two_pulses`

**An atom after two pulses with a long flight before each of them.** The first pulse `L` comes at the time `t` after the collision, the second one `L'` at the time `2t`,
and both have a profile. The atom splits up into parts, one for each way through the states. The first pulse acts on a part with the strength at the place `v_j` of its start
`j`, and the second one with the strength at the place `(v_j + v_k)/2` of its mean velocity.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_two_pulses.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] [DecidableEq ι] {L L' : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hA : 0 ≤ A)
  (hL : L.Regular A B) (hL' : L'.Regular A B) {v : ι → S → S} (fly : L.Flies v) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) {s₀ s₁ r₀ r₁ : ℝ} (hs : s₀ ≤ s₁) (hr : r₀ ≤ r₁)
  {W : ι → ℝ → S → Matrix ι ι ℂ} (hW : ∀ (j : ι), L.Turns (v j) s₀ s₁ (W j))
  (W0 : ∀ (j : ι) (κ : S), W j s₀ κ = 1) {W' : ι × ι → ℝ → S → Matrix ι ι ℂ}
  (hW' : ∀ (c : ι × ι), L'.Turns (fun κ => (1 / 2) • (v c.1 κ + v c.2 κ)) r₀ r₁ (W' c))
  (W0' : ∀ (c : ι × ι) (κ : S), W' c r₀ κ = 1) (f : ι → ↥(PhyslibColdAtoms.Scattering.Packet S))
  {a b : ℕ → ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (ha : ∀ (n : ℕ), L.Moves (t n) s₀ s₁ (a n))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a n s₀ - fun i =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ)))
              (f i)‖)
      Filter.atTop (nhds 0))
  (hb : ∀ (n : ℕ), L'.Moves (2 * t n) r₀ r₁ (b n))
  (flight :
    ∀ (n : ℕ) (i : ι),
      b n r₀ i =
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ)))
          (a n s₁ i)) :
  Filter.Tendsto
    (fun n =>
      ‖b n r₁ - fun i =>
          ∑ c,
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph (-(t n * (L.energy c.1 κ + L.energy c.2 κ))))
              (PhyslibColdAtoms.Scattering.pathPart (fun j => W j s₁) (fun c => W' c r₁) f i c)‖)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hA : 0 ≤ A`
- `hL : L.Regular A B`
- `hL' : L'.Regular A B`
- `fly : L.Flies v`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hs : s₀ ≤ s₁`
- `hr : r₀ ≤ r₁`
- `hW : ∀ (j : ι), L.Turns (v j) s₀ s₁ (W j)`
- `W0 : ∀ (j : ι) (κ : S), W j s₀ κ = 1`
- `hW' : ∀ (c : ι × ι), L'.Turns (fun κ => (1 / 2) • (v c.1 κ + v c.2 κ)) r₀ r₁ (W' c)`
- `W0' : ∀ (c : ι × ι) (κ : S), W' c r₀ κ = 1`
- `ha : ∀ (n : ℕ), L.Moves (t n) s₀ s₁ (a n)`
- `start : Filter.Tendsto (fun n => ‖a n s₀ - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ))) (f i)‖) Filter.atTop (nhds 0)`
- `hb : ∀ (n : ℕ), L'.Moves (2 * t n) r₀ r₁ (b n)`
- `flight : ∀ (n : ℕ) (i : ι), b n r₀ i = (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ))) (a n s₁ i)`

### `PhyslibColdAtoms.Scattering.tendsto_count_places`

**What the pulses miss ends up apart from the rest, and is counted on its own.** `place c` says at which place a part `c` of the atom is in the end. Parts at the same place have
the same phase and interfere, and parts at different places fly apart. Then the number of atoms in the state `i` with a momentum in `D` is the sum over the places.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_count_places.{u_1, u_2, u_3} {S : Type u_1}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {L L' : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hA : 0 ≤ A) (hL : L.Regular A B)
  (hL' : L'.Regular A B) {v : ι → S → S} (fly : L.Flies v) {t : ℕ → ℝ}
  (ht : Filter.Tendsto t Filter.atTop Filter.atTop) {s₀ s₁ r₀ r₁ : ℝ} (hs : s₀ ≤ s₁) (hr : r₀ ≤ r₁)
  {W : ι → ℝ → S → Matrix ι ι ℂ} (hW : ∀ (j : ι), L.Turns (v j) s₀ s₁ (W j))
  (W0 : ∀ (j : ι) (κ : S), W j s₀ κ = 1) {W' : ι × ι → ℝ → S → Matrix ι ι ℂ}
  (hW' : ∀ (c : ι × ι), L'.Turns (fun κ => (1 / 2) • (v c.1 κ + v c.2 κ)) r₀ r₁ (W' c))
  (W0' : ∀ (c : ι × ι) (κ : S), W' c r₀ κ = 1) (f : ι → ↥(PhyslibColdAtoms.Scattering.Packet S))
  {a b : ℕ → ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (ha : ∀ (n : ℕ), L.Moves (t n) s₀ s₁ (a n))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a n s₀ - fun i =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ)))
              (f i)‖)
      Filter.atTop (nhds 0))
  (hb : ∀ (n : ℕ), L'.Moves (2 * t n) r₀ r₁ (b n))
  (flight :
    ∀ (n : ℕ) (i : ι),
      b n r₀ i =
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ)))
          (a n s₁ i))
  {Λ : Type u_3} [Fintype Λ] [DecidableEq Λ] {place : ι × ι → Λ} {θ : Λ → S → ℝ}
  (mθ : ∀ (l : Λ), Measurable (θ l))
  (hθ : ∀ (c : ι × ι) (κ : S), L.energy c.1 κ + L.energy c.2 κ = θ (place c) κ)
  (apart : ∀ (l l' : Λ), l ≠ l' → ∃ w, w ≠ 0 ∧ ∃ e, ∀ (κ : S), θ l κ - θ l' κ = inner ℝ κ w + e)
  {D : Set S} (mD : MeasurableSet D) (i : ι) :
  Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.countIn D (b n r₁ i)) Filter.atTop
    (nhds
      (∑ l,
        PhyslibColdAtoms.Scattering.countIn D
          (∑ c with place c = l,
            PhyslibColdAtoms.Scattering.pathPart (fun j => W j s₁) (fun c => W' c r₁) f i c)))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hA : 0 ≤ A`
- `hL : L.Regular A B`
- `hL' : L'.Regular A B`
- `fly : L.Flies v`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `hs : s₀ ≤ s₁`
- `hr : r₀ ≤ r₁`
- `hW : ∀ (j : ι), L.Turns (v j) s₀ s₁ (W j)`
- `W0 : ∀ (j : ι) (κ : S), W j s₀ κ = 1`
- `hW' : ∀ (c : ι × ι), L'.Turns (fun κ => (1 / 2) • (v c.1 κ + v c.2 κ)) r₀ r₁ (W' c)`
- `W0' : ∀ (c : ι × ι) (κ : S), W' c r₀ κ = 1`
- `ha : ∀ (n : ℕ), L.Moves (t n) s₀ s₁ (a n)`
- `start : Filter.Tendsto (fun n => ‖a n s₀ - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ))) (f i)‖) Filter.atTop (nhds 0)`
- `hb : ∀ (n : ℕ), L'.Moves (2 * t n) r₀ r₁ (b n)`
- `flight : ∀ (n : ℕ) (i : ι), b n r₀ i = (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * L.energy i κ))) (a n s₁ i)`
- `mθ : ∀ (l : Λ), Measurable (θ l)`
- `hθ : ∀ (c : ι × ι) (κ : S), L.energy c.1 κ + L.energy c.2 κ = θ (place c) κ`
- `apart : ∀ (l l' : Λ), l ≠ l' → ∃ w, w ≠ 0 ∧ ∃ e, ∀ (κ : S), θ l κ - θ l' κ = inner ℝ κ w + e`
- `mD : MeasurableSet D`
