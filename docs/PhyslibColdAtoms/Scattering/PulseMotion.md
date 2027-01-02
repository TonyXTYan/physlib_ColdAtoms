# What a laser pulse with a profile does to a flying atom

Module `PhyslibColdAtoms.Scattering.PulseMotion`, source [`PhyslibColdAtoms/Scattering/PulseMotion.lean`](../../../PhyslibColdAtoms/Scattering/PulseMotion.lean).

## Overview

The equation of motion of an atom with a few momentum states in a laser beam whose strength depends on the place: `a_i' = -i ∑_j λ_ij(s) e^{isE_i} g_ij(x/T) e^{-isE_j} a_j`, for
the amplitudes without their free phases. The place `x` is an operator here, and doesn't commute with the energies. For a long flight the pulse still acts on each
momentum by itself, with the strength of the beam at the place of this momentum.

## Key results

* `Lasers`, `Lasers.push` : the lasers and the right side of the equation of motion.
* `Lasers.Moves` : **a solution of the equation of motion** during a pulse.
* `Lasers.Turns` : the same for an atom at a known place, a matrix for each momentum.
* `hasDerivWithinAt_branchSum` : the matrices nearly solve the equation of motion, up to `Lasers.placeError`.
* `Lasers.Moves.tendsto_branches` : **the solution tends to what the matrices give**, uniformly during the pulse. The atom may consist of several parts with other
  phases, and each part sees the beam at its own place.

## Hypotheses

Finitely many momentum states. The energies and the profiles are continuous, and the strengths and the profiles are bounded (`Lasers.Regular`). A beam is as wide as a fixed part
of the distance that the atoms fly.

## A. The equation of motion

### `PhyslibColdAtoms.Scattering.Lasers`

**The lasers.** `energy i κ` is the energy over `ħ` of the state `i` for the momentum `κ`. The pulse takes the state `j` to the state `i` with the strength
`strength i j s` at the time `s`, times `profile i j v` at the place `x = vT`, where `T` is the time since the collision.

```lean
structure PhyslibColdAtoms.Scattering.Lasers.{u_3, u_4} (ι : Type u_3) (S : Type u_4) : Type (max u_3 u_4)
```

Definition:

```lean
structure Lasers (ι S : Type*) where
  energy : ι → S → ℝ
  strength : ι → ι → ℝ → ℂ
  profile : ι → ι → S → ℂ
```

### `PhyslibColdAtoms.Scattering.Lasers.Regular`

What is needed of the lasers: continuous energies, continuous profiles, and bounds.

```lean
structure PhyslibColdAtoms.Scattering.Lasers.Regular.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  {ι : Type u_2} (L : PhyslibColdAtoms.Scattering.Lasers ι S) (A B : ℝ) : Prop
```

Definition:

```lean
structure Lasers.Regular (L : Lasers ι S) (A B : ℝ) : Prop where
  energy : ∀ i, Continuous (L.energy i)
  profile : ∀ i j, Continuous (L.profile i j)
  strength_le : ∀ i j s, ‖L.strength i j s‖ ≤ A
  profile_le : ∀ i j v, ‖L.profile i j v‖ ≤ B
```

### `PhyslibColdAtoms.Scattering.Lasers.push`

The right side of the Schrödinger equation of an atom in the beam, for the amplitudes without their free phases `e^{-isE}`:
`a_i' = -i ∑_j λ_ij(s) e^{isE_i} g_ij(x/T) e^{-isE_j} a_j`.

```lean
def PhyslibColdAtoms.Scattering.Lasers.push.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (L : PhyslibColdAtoms.Scattering.Lasers ι S) (T s : ℝ)
  (a : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) (i : ι) :
  ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def push (T s : ℝ) (a : ι → Packet S) (i : ι) : Packet S :=
  -Complex.I • ∑ j, L.strength i j s • mult (fun κ => ph (s * L.energy i κ)) (atPlace (L.profile i j) T (mult (fun κ => ph (-(s * L.energy j κ))) (a j)))
```

### `PhyslibColdAtoms.Scattering.Lasers.Moves`

**An atom in the beam** from the time `s₀` to the time `s₁`. The derivative is from the right, since a laser may be switched on and off at once.

```lean
structure PhyslibColdAtoms.Scattering.Lasers.Moves.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (L : PhyslibColdAtoms.Scattering.Lasers ι S) (T s₀ s₁ : ℝ)
  (a : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) : Prop
```

Definition:

```lean
structure Moves (T s₀ s₁ : ℝ) (a : ℝ → ι → Packet S) : Prop where
  cont : ContinuousOn a (Icc s₀ s₁)
  deriv : ∀ s ∈ Ico s₀ s₁, HasDerivWithinAt a (L.push T s (a s)) (Ici s) s
```

### `PhyslibColdAtoms.Scattering.Lasers.Turns`

**The same for an atom at a known place**: a matrix for each momentum `κ`, for the atom at the place `u κ`.

```lean
structure PhyslibColdAtoms.Scattering.Lasers.Turns.{u_1, u_2} {S : Type u_1} [MeasurableSpace S]
  {ι : Type u_2} [Fintype ι] (L : PhyslibColdAtoms.Scattering.Lasers ι S) [DecidableEq ι]
  (u : S → S) (s₀ s₁ : ℝ) (W : ℝ → S → Matrix ι ι ℂ) : Prop
```

Definition:

```lean
structure Turns [DecidableEq ι] (u : S → S) (s₀ s₁ : ℝ) (W : ℝ → S → Matrix ι ι ℂ) : Prop where
  meas : ∀ s i j, Measurable fun κ => W s κ i j
  bdd : ∃ C, ∀ s ∈ Icc s₀ s₁, ∀ κ i j, ‖W s κ i j‖ ≤ C
  cont : ∀ κ i j, ContinuousOn (fun s => W s κ i j) (Icc s₀ s₁)
  deriv : ∀ s ∈ Ico s₀ s₁, ∀ κ i j, HasDerivWithinAt (fun s => W s κ i j)
    (-Complex.I * ∑ k, L.strength i k s * (L.profile i k (u κ) * ph (s * (L.energy i κ - L.energy k κ))) * W s κ k j) (Ici s) s
```

### `PhyslibColdAtoms.Scattering.Lasers.norm_push_le`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.norm_push_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B)
  (hA : 0 ≤ A) (T s : ℝ) (a : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ‖L.push T s a‖ ≤ ↑(Fintype.card ι) * (A * B) * ‖a‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`

### `PhyslibColdAtoms.Scattering.Lasers.push_sub`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.push_sub.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} (T s : ℝ)
  (a b : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  L.push T s a - L.push T s b = L.push T s (a - b)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

## B. Limits that hold for all times of a pulse at once

### `PhyslibColdAtoms.Scattering.eventually_small_on_path`

Bounded linear maps that fall to zero on each vector do so for all vectors of a compact path at once.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_small_on_path.{u_3, u_4} {V : Type u_3} {V' : Type u_4}
  [NormedAddCommGroup V] [NormedAddCommGroup V'] {D : ℕ → V →+ V'} {C : ℝ}
  (hC : ∀ (n : ℕ) (v : V), ‖(D n) v‖ ≤ C * ‖v‖)
  (h : ∀ (v : V), Filter.Tendsto (fun n => ‖(D n) v‖) Filter.atTop (nhds 0)) {γ : ℝ → V} {a b : ℝ}
  (hγ : ContinuousOn γ (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop, ∀ s ∈ Set.Icc a b, ‖(D n) (γ s)‖ ≤ ε
```

Hypotheses:

- `hC : ∀ (n : ℕ) (v : V), ‖(D n) v‖ ≤ C * ‖v‖`
- `h : ∀ (v : V), Filter.Tendsto (fun n => ‖(D n) v‖) Filter.atTop (nhds 0)`
- `hγ : ContinuousOn γ (Set.Icc a b)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.gronwall_small`

The bound of Grönwall's lemma falls to zero with its two small numbers.

```lean
theorem PhyslibColdAtoms.Scattering.gronwall_small {K x : ℝ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
  ∃ «δ» > 0, ∀ y ∈ Set.Icc 0 x, gronwallBound «δ» K «δ» y ≤ ε
```

Hypotheses:

- `hK : 0 < K`
- `hε : 0 < ε`

## C. The amplitudes of an atom at a known place

### `PhyslibColdAtoms.Scattering.turned`

The amplitudes after the matrix.

```lean
def PhyslibColdAtoms.Scattering.turned.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (W : S → Matrix ι ι ℂ) (F : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) (i : ι) :
  ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def turned (W : S → Matrix ι ι ℂ) (F : ι → Packet S) (i : ι) : Packet S := ∑ j, mult (fun κ => W κ i j) (F j)
```

### `PhyslibColdAtoms.Scattering.Lasers.Turns.tame`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.tame.{u_1, u_2} {S : Type u_1} [MeasurableSpace S]
  {ι : Type u_2} [Fintype ι] [DecidableEq ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S}
  {u : S → S} {s₀ s₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ} (h : L.Turns u s₀ s₁ W) {s : ℝ}
  (hs : s ∈ Set.Icc s₀ s₁) (i j : ι) : PhyslibColdAtoms.Scattering.Tame fun κ => W s κ i j
```

Hypotheses:

- `h : L.Turns u s₀ s₁ W`
- `hs : s ∈ Set.Icc s₀ s₁`

### `PhyslibColdAtoms.Scattering.Lasers.Turns.continuousOn_turned`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.continuousOn_turned.{u_1, u_2} {S : Type u_1}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {u : S → S} {s₀ s₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ}
  (h : L.Turns u s₀ s₁ W) (F : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ContinuousOn (fun s => PhyslibColdAtoms.Scattering.turned (W s) F) (Set.Icc s₀ s₁)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Turns u s₀ s₁ W`

### `PhyslibColdAtoms.Scattering.Lasers.Turns.continuousOn_phase_turned`

The same with the free phases.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.continuousOn_phase_turned.{u_1, u_2} {S : Type u_1}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {u : S → S} {s₀ s₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ}
  (h : L.Turns u s₀ s₁ W) (cE : ∀ (i : ι), Continuous (L.energy i))
  (F : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) (k : ι) :
  ContinuousOn
    (fun s =>
      (PhyslibColdAtoms.Scattering.mult fun κ =>
          PhyslibQuantumMechanics.Bragg.ph (-(s * L.energy k κ)))
        (PhyslibColdAtoms.Scattering.turned (W s) F k))
    (Set.Icc s₀ s₁)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Turns u s₀ s₁ W`
- `cE : ∀ (i : ι), Continuous (L.energy i)`

### `PhyslibColdAtoms.Scattering.Lasers.Turns.norm_rate_le`

The rate at which the matrix changes.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.norm_rate_le.{u_1, u_2} {S : Type u_1}
  [NormedAddCommGroup S] {ι : Type u_2} [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S}
  {A B : ℝ} {u : S → S} {s₀ s₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ} (hL : L.Regular A B) (hA : 0 ≤ A)
  {C : ℝ} (hC : ∀ s ∈ Set.Icc s₀ s₁, ∀ (κ : S) (i j : ι), ‖W s κ i j‖ ≤ C) {s : ℝ}
  (hs : s ∈ Set.Icc s₀ s₁) (κ : S) (i j : ι) :
  ‖-Complex.I *
        ∑ k,
          L.strength i k s *
              (L.profile i k (u κ) *
                PhyslibQuantumMechanics.Bragg.ph (s * (L.energy i κ - L.energy k κ))) *
            W s κ k j‖ ≤
    ↑(Fintype.card ι) * (A * B * C)
```

Hypotheses:

- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `hC : ∀ s ∈ Set.Icc s₀ s₁, ∀ (κ : S) (i j : ι), ‖W s κ i j‖ ≤ C`
- `hs : s ∈ Set.Icc s₀ s₁`

### `PhyslibColdAtoms.Scattering.Lasers.Turns.hasDerivWithinAt_turned`

**The amplitudes follow the matrix in time.**

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.hasDerivWithinAt_turned.{u_1, u_2} {S : Type u_1}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {ι : Type u_2} [Fintype ι] [DecidableEq ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} {u : S → S} {s₀ s₁ : ℝ}
  {W : ℝ → S → Matrix ι ι ℂ} (h : L.Turns u s₀ s₁ W) (hL : L.Regular A B) (hA : 0 ≤ A)
  (cu : Measurable u) (F : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) {s : ℝ}
  (hs : s ∈ Set.Ico s₀ s₁) (i : ι) :
  HasDerivWithinAt (fun s => PhyslibColdAtoms.Scattering.turned (W s) F i)
    (-Complex.I •
      ∑ k,
        L.strength i k s •
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              L.profile i k (u κ) *
                PhyslibQuantumMechanics.Bragg.ph (s * (L.energy i κ - L.energy k κ)))
            (PhyslibColdAtoms.Scattering.turned (W s) F k))
    (Set.Ici s) s
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Turns u s₀ s₁ W`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `cu : Measurable u`
- `hs : s ∈ Set.Ico s₀ s₁`

## D. An atom that is at several places

### `PhyslibColdAtoms.Scattering.branchSum`

The sum of several packets, each with its own fast phase.

```lean
def PhyslibColdAtoms.Scattering.branchSum.{u_1, u_2, u_3} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  {β : Type u_3} [Fintype β] (θ : β → S → ℝ) (G : β → ι → ↥(PhyslibColdAtoms.Scattering.Packet S))
  (i : ι) : ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def branchSum (θ : β → S → ℝ) (G : β → ι → Packet S) (i : ι) : Packet S := ∑ b, mult (fun κ => ph (-θ b κ)) (G b i)
```

### `PhyslibColdAtoms.Scattering.placeGap`

How far a function of the place is from the function of the momentum, for a packet with a fast phase.

```lean
def PhyslibColdAtoms.Scattering.placeGap.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (g : S → ℂ)
  (u : S → S) (T : ℝ) (θ : S → ℝ) :
  ↥(PhyslibColdAtoms.Scattering.Packet S) →L[ℂ] ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def placeGap (g : S → ℂ) (u : S → S) (T : ℝ) (θ : S → ℝ) : Packet S →L[ℂ] Packet S :=
  atPlace g T ∘L mult (fun κ => ph (-θ κ)) - mult (fun κ => ph (-θ κ)) ∘L mult (fun κ => g (u κ))
```

### `PhyslibColdAtoms.Scattering.placeGap_apply`

```lean
theorem PhyslibColdAtoms.Scattering.placeGap_apply.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (g : S → ℂ)
  (u : S → S) (T : ℝ) (θ : S → ℝ) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.placeGap g u T θ) f =
    (PhyslibColdAtoms.Scattering.atPlace g T)
        ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ κ)) f) -
      (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ κ))
        ((PhyslibColdAtoms.Scattering.mult fun κ => g (u κ)) f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.norm_placeGap_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_placeGap_le.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {g : S → ℂ}
  (cg : Continuous g) {B : ℝ} (hB : ∀ (x : S), ‖g x‖ ≤ B) {u : S → S} (cu : Measurable u) (T : ℝ)
  {θ : S → ℝ} (mθ : Measurable θ) (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ‖(PhyslibColdAtoms.Scattering.placeGap g u T θ) f‖ ≤ 2 * B * ‖f‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `cg : Continuous g`
- `hB : ∀ (x : S), ‖g x‖ ≤ B`
- `cu : Measurable u`
- `mθ : Measurable θ`

### `PhyslibColdAtoms.Scattering.push_term`

One term of the equation of motion, and what is left when the place is read off from the momentum.

```lean
theorem PhyslibColdAtoms.Scattering.push_term.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {g : S → ℂ}
  (cg : Continuous g) {B : ℝ} (hB : ∀ (x : S), ‖g x‖ ≤ B) {u : S → S} (cu : Measurable u) (T s : ℝ)
  {θ e e' : S → ℝ} (mθ : Measurable θ) (me : Measurable e) (me' : Measurable e')
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (s * e κ))
        ((PhyslibColdAtoms.Scattering.atPlace g T)
          ((PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph (-(s * e' κ)))
            ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ κ))
              f))) -
      (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ κ))
        ((PhyslibColdAtoms.Scattering.mult fun κ =>
            g (u κ) * PhyslibQuantumMechanics.Bragg.ph (s * (e κ - e' κ)))
          f) =
    (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (s * e κ))
      ((PhyslibColdAtoms.Scattering.placeGap g u T θ)
        ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(s * e' κ)))
          f))
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `cg : Continuous g`
- `hB : ∀ (x : S), ‖g x‖ ≤ B`
- `cu : Measurable u`
- `mθ : Measurable θ`
- `me : Measurable e`
- `me' : Measurable e'`

### `PhyslibColdAtoms.Scattering.Lasers.placeError`

What is missing in the equation of motion when the places are read off from the momenta.

```lean
def PhyslibColdAtoms.Scattering.Lasers.placeError.{u_1, u_2, u_3} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {β : Type u_3} [Fintype β] (L : PhyslibColdAtoms.Scattering.Lasers ι S)
  (u : β → S → S) (T : ℝ) (Θ : β → S → ℝ) (s : ℝ)
  (G : β → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) (i : ι) :
  ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def Lasers.placeError (L : Lasers ι S) (u : β → S → S) (T : ℝ) (Θ : β → S → ℝ) (s : ℝ) (G : β → ι → Packet S) (i : ι) : Packet S :=
  Complex.I • ∑ b, ∑ k, L.strength i k s • mult (fun κ => ph (s * L.energy i κ)) (placeGap (L.profile i k) (u b) T (Θ b) (mult (fun κ => ph (-(s * L.energy k κ))) (G b k)))
```

### `PhyslibColdAtoms.Scattering.hasDerivWithinAt_branchSum`

**The amplitudes of the model nearly solve the equation of motion.**

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivWithinAt_branchSum.{u_1, u_2, u_3} {S : Type u_1}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {ι : Type u_2} [Fintype ι] [DecidableEq ι] {β : Type u_3} [Fintype β]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B) (hA : 0 ≤ A) (T : ℝ)
  {Θ : β → S → ℝ} (cΘ : ∀ (b : β), Measurable (Θ b)) {u : β → S → S}
  (cu : ∀ (b : β), Measurable (u b)) {s₀ s₁ : ℝ} {W : β → ℝ → S → Matrix ι ι ℂ}
  (hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b)) (F : β → ι → ↥(PhyslibColdAtoms.Scattering.Packet S))
  {s : ℝ} (hs : s ∈ Set.Ico s₀ s₁) :
  HasDerivWithinAt
    (fun s =>
      PhyslibColdAtoms.Scattering.branchSum Θ fun b =>
        PhyslibColdAtoms.Scattering.turned (W b s) (F b))
    (L.push T s
        (PhyslibColdAtoms.Scattering.branchSum Θ fun b =>
          PhyslibColdAtoms.Scattering.turned (W b s) (F b)) +
      L.placeError u T Θ s fun b => PhyslibColdAtoms.Scattering.turned (W b s) (F b))
    (Set.Ici s) s
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `cΘ : ∀ (b : β), Measurable (Θ b)`
- `cu : ∀ (b : β), Measurable (u b)`
- `hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b)`
- `hs : s ∈ Set.Ico s₀ s₁`

### `PhyslibColdAtoms.Scattering.norm_placeError_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_placeError_le.{u_1, u_2, u_3} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {β : Type u_3} [Fintype β] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ}
  (hL : L.Regular A B) (u : β → S → S) (T : ℝ) (Θ : β → S → ℝ) (s : ℝ)
  (G : β → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) (i : ι) :
  ‖L.placeError u T Θ s G i‖ ≤
    A *
      ∑ b,
        ∑ k,
          ‖(PhyslibColdAtoms.Scattering.placeGap (L.profile i k) (u b) T (Θ b))
              ((PhyslibColdAtoms.Scattering.mult fun κ =>
                  PhyslibQuantumMechanics.Bragg.ph (-(s * L.energy k κ)))
                (G b k))‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`

### `PhyslibColdAtoms.Scattering.Lasers.Moves.eventually_branches`

**What a pulse does to an atom after a long flight**, at all times of the pulse at once. The atom may be at several places `b`, with a packet `e^{-iΘ_b}F_b` at each. At the place `b` the pulse
acts as the matrix `W b` for an atom that rests there. The packets of all places add up.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Moves.eventually_branches.{u_1, u_2, u_3} {S : Type u_1}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {ι : Type u_2} [Fintype ι] [DecidableEq ι] {β : Type u_3} [Fintype β]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B) (hA : 0 ≤ A)
  {T : ℕ → ℝ} (hT : Filter.Tendsto T Filter.atTop Filter.atTop) {Θ : β → ℕ → S → ℝ}
  (cΘ : ∀ (b : β) (n : ℕ), Measurable (Θ b n)) {u : β → S → S} (cu : ∀ (b : β), Measurable (u b))
  (h :
    ∀ (b : β) (η κ : S),
      Filter.Tendsto (fun n => Θ b n κ - Θ b n (κ - (T n)⁻¹ • η)) Filter.atTop
        (nhds (inner ℝ η (u b κ))))
  {s₀ s₁ : ℝ} {W : β → ℝ → S → Matrix ι ι ℂ} (hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b))
  (F : β → ι → ↥(PhyslibColdAtoms.Scattering.Packet S))
  {a : ℕ → ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (ha : ∀ (n : ℕ), L.Moves (T n) s₀ s₁ (a n))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a n s₀ -
            PhyslibColdAtoms.Scattering.branchSum (fun b => Θ b n) fun b =>
              PhyslibColdAtoms.Scattering.turned (W b s₀) (F b)‖)
      Filter.atTop (nhds 0))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ s ∈ Set.Icc s₀ s₁,
      ‖a n s -
            PhyslibColdAtoms.Scattering.branchSum (fun b => Θ b n) fun b =>
              PhyslibColdAtoms.Scattering.turned (W b s) (F b)‖ <
        ε
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `hT : Filter.Tendsto T Filter.atTop Filter.atTop`
- `cΘ : ∀ (b : β) (n : ℕ), Measurable (Θ b n)`
- `cu : ∀ (b : β), Measurable (u b)`
- `h : ∀ (b : β) (η κ : S), Filter.Tendsto (fun n => Θ b n κ - Θ b n (κ - (T n)⁻¹ • η)) Filter.atTop (nhds (inner ℝ η (u b κ)))`
- `hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b)`
- `ha : ∀ (n : ℕ), L.Moves (T n) s₀ s₁ (a n)`
- `start : Filter.Tendsto (fun n => ‖a n s₀ - PhyslibColdAtoms.Scattering.branchSum (fun b => Θ b n) fun b => PhyslibColdAtoms.Scattering.turned (W b s₀) (F b)‖) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.Lasers.Moves.tendsto_branches`

The same at one time of the pulse.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Moves.tendsto_branches.{u_1, u_2, u_3} {S : Type u_1}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {ι : Type u_2} [Fintype ι] [DecidableEq ι] {β : Type u_3} [Fintype β]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B) (hA : 0 ≤ A)
  {T : ℕ → ℝ} (hT : Filter.Tendsto T Filter.atTop Filter.atTop) {Θ : β → ℕ → S → ℝ}
  (cΘ : ∀ (b : β) (n : ℕ), Measurable (Θ b n)) {u : β → S → S} (cu : ∀ (b : β), Measurable (u b))
  (h :
    ∀ (b : β) (η κ : S),
      Filter.Tendsto (fun n => Θ b n κ - Θ b n (κ - (T n)⁻¹ • η)) Filter.atTop
        (nhds (inner ℝ η (u b κ))))
  {s₀ s₁ : ℝ} {W : β → ℝ → S → Matrix ι ι ℂ} (hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b))
  (F : β → ι → ↥(PhyslibColdAtoms.Scattering.Packet S))
  {a : ℕ → ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (ha : ∀ (n : ℕ), L.Moves (T n) s₀ s₁ (a n))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a n s₀ -
            PhyslibColdAtoms.Scattering.branchSum (fun b => Θ b n) fun b =>
              PhyslibColdAtoms.Scattering.turned (W b s₀) (F b)‖)
      Filter.atTop (nhds 0))
  {s : ℝ} (hs : s ∈ Set.Icc s₀ s₁) :
  Filter.Tendsto
    (fun n =>
      ‖a n s -
          PhyslibColdAtoms.Scattering.branchSum (fun b => Θ b n) fun b =>
            PhyslibColdAtoms.Scattering.turned (W b s) (F b)‖)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `hT : Filter.Tendsto T Filter.atTop Filter.atTop`
- `cΘ : ∀ (b : β) (n : ℕ), Measurable (Θ b n)`
- `cu : ∀ (b : β), Measurable (u b)`
- `h : ∀ (b : β) (η κ : S), Filter.Tendsto (fun n => Θ b n κ - Θ b n (κ - (T n)⁻¹ • η)) Filter.atTop (nhds (inner ℝ η (u b κ)))`
- `hW : ∀ (b : β), L.Turns (u b) s₀ s₁ (W b)`
- `ha : ∀ (n : ℕ), L.Moves (T n) s₀ s₁ (a n)`
- `start : Filter.Tendsto (fun n => ‖a n s₀ - PhyslibColdAtoms.Scattering.branchSum (fun b => Θ b n) fun b => PhyslibColdAtoms.Scattering.turned (W b s₀) (F b)‖) Filter.atTop (nhds 0)`
- `hs : s ∈ Set.Icc s₀ s₁`
