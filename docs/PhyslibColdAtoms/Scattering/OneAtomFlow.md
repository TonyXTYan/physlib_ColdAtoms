# The motion of a pair is the motion of its atoms, one after the other

Module `PhyslibColdAtoms.Scattering.OneAtomFlow`, source [`PhyslibColdAtoms/Scattering/OneAtomFlow.lean`](../../../PhyslibColdAtoms/Scattering/OneAtomFlow.lean).

## Overview

The lasers of the two atoms of a pair act on different atoms. So the motion of the pair in both lasers is the motion in the lasers of one atom, followed by the motion in those of the other one, although both pulses
come at the same time.

## Key results

* `Lasers.endMap` : the amplitudes at the end of a pulse as a linear map of those at its start. It keeps the number of atoms, and `endMap_surjective` says that every end has a start.
* `endMap_factor` : **the motion in two lasers whose pushes commute is one motion after the other.**

## Hypotheses

Real lasers (`Lasers.Hermitian`) that are switched on and off, with bounded strengths and profiles.

## A. The amplitudes at the end of a pulse

### `PhyslibColdAtoms.Scattering.Lasers.pushMap`

The right side of the equation of motion as a linear map of the amplitudes.

```lean
def PhyslibColdAtoms.Scattering.Lasers.pushMap.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (L : PhyslibColdAtoms.Scattering.Lasers ι S) (T s : ℝ) :
  (ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) →L[ℂ] ι → ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def Lasers.pushMap (L : Lasers ι S) (T s : ℝ) : (ι → Packet S) →L[ℂ] (ι → Packet S) :=
  ContinuousLinearMap.pi fun i => -Complex.I • ∑ j, L.strength i j s • ((mult fun κ => ph (s * L.energy i κ)) ∘L atPlace (L.profile i j) T ∘L (mult fun κ => ph (-(s * L.energy j κ))) ∘L
    ContinuousLinearMap.proj j)
```

### `PhyslibColdAtoms.Scattering.Lasers.pushMap_apply`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.pushMap_apply.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (L : PhyslibColdAtoms.Scattering.Lasers ι S) (T s : ℝ)
  (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) : (L.pushMap T s) x = L.push T s x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.Lasers.Sound`

Real lasers with bounds that are switched on and off.

```lean
structure PhyslibColdAtoms.Scattering.Lasers.Sound.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  {ι : Type u_2} (L : PhyslibColdAtoms.Scattering.Lasers ι S) (A B : ℝ) : Prop
```

Definition:

```lean
structure Lasers.Sound (L : Lasers ι S) (A B : ℝ) : Prop where
  regular : L.Regular A B
  nonneg : 0 ≤ A
  hermitian : L.Hermitian
  switched : Lasers.Switched fun s i j => L.strength i j s
```

### `PhyslibColdAtoms.Scattering.Lasers.Moves.mono_right`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Moves.mono_right.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {T s₀ s₁ s₂ : ℝ}
  {a : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} (h : L.Moves T s₀ s₁ a) (hs : s₂ ≤ s₁) :
  L.Moves T s₀ s₂ a
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Moves T s₀ s₁ a`
- `hs : s₂ ≤ s₁`

### `PhyslibColdAtoms.Scattering.Lasers.Moves.mono_left`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Moves.mono_left.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {T s₀ s₁ s₂ : ℝ}
  {a : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} (h : L.Moves T s₀ s₁ a) (hs : s₀ ≤ s₂) :
  L.Moves T s₂ s₁ a
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Moves T s₀ s₁ a`
- `hs : s₀ ≤ s₂`

### `PhyslibColdAtoms.Scattering.Lasers.Moves.congr`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Moves.congr.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {T s₀ s₁ : ℝ}
  {a b : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} (h : L.Moves T s₀ s₁ a)
  (e : ∀ s ∈ Set.Icc s₀ s₁, b s = a s) : L.Moves T s₀ s₁ b
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Moves T s₀ s₁ a`
- `e : ∀ s ∈ Set.Icc s₀ s₁, b s = a s`

### `PhyslibColdAtoms.Scattering.Lasers.Moves.map`

A linear map that commutes with the push takes solutions to solutions.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Moves.map.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {T s₀ s₁ : ℝ}
  {a : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} (h : L.Moves T s₀ s₁ a)
  (Q :
    (ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) →L[ℂ] ι → ↥(PhyslibColdAtoms.Scattering.Packet S))
  (hQ : ∀ (s : ℝ), Commute Q (L.pushMap T s)) : L.Moves T s₀ s₁ fun s => Q (a s)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Moves T s₀ s₁ a`
- `hQ : ∀ (s : ℝ), Commute Q (L.pushMap T s)`

### `PhyslibColdAtoms.Scattering.Lasers.Moves.add`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Moves.add.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {T s₀ s₁ : ℝ}
  {a b : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} (h : L.Moves T s₀ s₁ a)
  (h' : L.Moves T s₀ s₁ b) : L.Moves T s₀ s₁ (a + b)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Moves T s₀ s₁ a`
- `h' : L.Moves T s₀ s₁ b`

### `PhyslibColdAtoms.Scattering.Lasers.Moves.smul`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Moves.smul.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {T s₀ s₁ : ℝ}
  {a : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} (h : L.Moves T s₀ s₁ a) (c : ℂ) :
  L.Moves T s₀ s₁ (c • a)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Moves T s₀ s₁ a`

### `PhyslibColdAtoms.Scattering.Lasers.norm_le_sizeOf₂'`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.norm_le_sizeOf₂'.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ‖x‖ ≤ PhyslibColdAtoms.Scattering.sizeOf₂ x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.Lasers.sizeOf₂_le_card`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.sizeOf₂_le_card.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.sizeOf₂ x ≤ ↑(Fintype.card ι) * ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.Lasers.endMap`

**The amplitudes at the time `s` as a linear map of those at the time `s₀`.**

```lean
def PhyslibColdAtoms.Scattering.Lasers.endMap.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (h : L.Sound A B)
  (T s₀ s : ℝ) :
  (ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) →L[ℂ] ι → ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def endMap (h : L.Sound A B) (T s₀ s : ℝ) : (ι → Packet S) →L[ℂ] (ι → Packet S) :=
  LinearMap.mkContinuous
    { toFun := fun x => if hs : s₀ ≤ s then (solvable h.regular h.switched T hs x).choose s else 0
      map_add' := fun x y => by
        split_ifs with hs
        · have cx := (solvable h.regular h.switched T hs x).choose_spec
          have cy := (solvable h.regular h.switched T hs y).choose_spec
          have cz := (solvable h.regular h.switched T hs (x + y)).choose_spec
          exact cz.1.unique h.regular h.nonneg (cx.1.add cy.1) (by rw [cz.2, Pi.add_apply, cx.2, cy.2]) s ⟨hs, le_rfl⟩
        · simp
      map_smul' := fun c x => by
        split_ifs with hs
        · have cx := (solvable h.regular h.switched T hs x).choose_spec
          have cz := (solvable h.regular h.switched T hs (c • x)).choose_spec
          exact cz.1.unique h.regular h.nonneg (cx.1.smul c) (by rw [cz.2, Pi.smul_apply, cx.2]) s ⟨hs, le_rfl⟩
        · simp }
    (Fintype.card ι) fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hs
      · have cx := (solvable h.regular h.switched T hs x).choose_spec
        exact (norm_le_sizeOf₂' _).trans ((cx.1.sizeOf₂_le h.regular h.hermitian ⟨hs, le_rfl⟩).trans (by rw [cx.2]; exact sizeOf₂_le_card x))
      · rw [norm_zero]; positivity
```

### `PhyslibColdAtoms.Scattering.Lasers.Moves.eq_endMap`

Every solution is given by this map.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Moves.eq_endMap.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B T s₀ s₁ : ℝ} (h : L.Sound A B)
  {a : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} (ha : L.Moves T s₀ s₁ a) {s : ℝ}
  (hs : s ∈ Set.Icc s₀ s₁) : a s = (PhyslibColdAtoms.Scattering.Lasers.endMap h T s₀ s) (a s₀)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Sound A B`
- `ha : L.Moves T s₀ s₁ a`
- `hs : s ∈ Set.Icc s₀ s₁`

### `PhyslibColdAtoms.Scattering.Lasers.moves_endMap`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.moves_endMap.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B s₀ s₁ : ℝ} (h : L.Sound A B) (T : ℝ)
  (hs : s₀ ≤ s₁) (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  L.Moves T s₀ s₁ fun s => (PhyslibColdAtoms.Scattering.Lasers.endMap h T s₀ s) x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Sound A B`
- `hs : s₀ ≤ s₁`

### `PhyslibColdAtoms.Scattering.Lasers.endMap_start`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.endMap_start.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (h : L.Sound A B) (T s₀ : ℝ)
  (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.Lasers.endMap h T s₀ s₀) x = x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Sound A B`

### `PhyslibColdAtoms.Scattering.Lasers.norm_endMap_le`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.norm_endMap_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (h : L.Sound A B) (T s₀ s : ℝ)
  (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ‖(PhyslibColdAtoms.Scattering.Lasers.endMap h T s₀ s) x‖ ≤ ↑(Fintype.card ι) * ‖x‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Sound A B`

### `PhyslibColdAtoms.Scattering.Lasers.commute_endMap`

It commutes with whatever commutes with the push.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.commute_endMap.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B s₀ s₁ : ℝ} (h : L.Sound A B) (T : ℝ)
  (hs : s₀ ≤ s₁)
  {Q :
    (ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) →L[ℂ] ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (hQ : ∀ (s : ℝ), Commute Q (L.pushMap T s)) :
  Commute Q (PhyslibColdAtoms.Scattering.Lasers.endMap h T s₀ s₁)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Sound A B`
- `hs : s₀ ≤ s₁`
- `hQ : ∀ (s : ℝ), Commute Q (L.pushMap T s)`

## B. Every end has a start

### `PhyslibColdAtoms.Scattering.Lasers.endMap_trans`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.endMap_trans.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B s₀ s₁ s₂ : ℝ} (h : L.Sound A B)
  (T : ℝ) (h01 : s₀ ≤ s₁) (h12 : s₁ ≤ s₂) (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.Lasers.endMap h T s₀ s₂) x =
    (PhyslibColdAtoms.Scattering.Lasers.endMap h T s₁ s₂)
      ((PhyslibColdAtoms.Scattering.Lasers.endMap h T s₀ s₁) x)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Sound A B`
- `h01 : s₀ ≤ s₁`
- `h12 : s₁ ≤ s₂`

### `PhyslibColdAtoms.Scattering.Lasers.endMap_surjective_short`

For a short time the map is close to the identity, so it takes every value.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.endMap_surjective_short.{u_1, u_2} {S : Type u_1}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {ι : Type u_2} [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S}
  {A B s₀ s₁ : ℝ} (h : L.Sound A B) (T : ℝ) (hs : s₀ ≤ s₁)
  (small : |↑(Fintype.card ι) * (A * B)| * ↑(Fintype.card ι) * (s₁ - s₀) ≤ 1 / 2) :
  Function.Surjective ⇑(PhyslibColdAtoms.Scattering.Lasers.endMap h T s₀ s₁)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Sound A B`
- `hs : s₀ ≤ s₁`
- `small : |↑(Fintype.card ι) * (A * B)| * ↑(Fintype.card ι) * (s₁ - s₀) ≤ 1 / 2`

### `PhyslibColdAtoms.Scattering.Lasers.endMap_surjective`

**Every end has a start.**

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.endMap_surjective.{u_1, u_2} {S : Type u_1}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {ι : Type u_2} [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S}
  {A B s₀ s₁ : ℝ} (h : L.Sound A B) (T : ℝ) (hs : s₀ ≤ s₁) :
  Function.Surjective ⇑(PhyslibColdAtoms.Scattering.Lasers.endMap h T s₀ s₁)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Sound A B`
- `hs : s₀ ≤ s₁`

## C. Two lasers whose pushes commute

### `PhyslibColdAtoms.Scattering.Lasers.endMap_factor`

**The motion in two lasers whose pushes commute is one motion after the other.**

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.endMap_factor.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B s₀ s₁ : ℝ}
  {La Lb : PhyslibColdAtoms.Scattering.Lasers ι S} {A' B' A'' B'' : ℝ} (h : L.Sound A B)
  (ha : La.Sound A' B') (hb : Lb.Sound A'' B'') (T : ℝ)
  (sum : ∀ (s : ℝ), L.pushMap T s = La.pushMap T s + Lb.pushMap T s)
  (comm : ∀ (r s : ℝ), Commute (La.pushMap T r) (Lb.pushMap T s)) (hs : s₀ ≤ s₁) :
  PhyslibColdAtoms.Scattering.Lasers.endMap h T s₀ s₁ =
    PhyslibColdAtoms.Scattering.Lasers.endMap ha T s₀ s₁ *
      PhyslibColdAtoms.Scattering.Lasers.endMap hb T s₀ s₁
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : L.Sound A B`
- `ha : La.Sound A' B'`
- `hb : Lb.Sound A'' B''`
- `sum : ∀ (s : ℝ), L.pushMap T s = La.pushMap T s + Lb.pushMap T s`
- `comm : ∀ (r s : ℝ), Commute (La.pushMap T r) (Lb.pushMap T s)`
- `hs : s₀ ≤ s₁`
