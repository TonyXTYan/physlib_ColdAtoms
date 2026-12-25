# A flight keeps all scalar products

Module `PhyslibColdAtoms.Scattering.FlightSize`, source [`PhyslibColdAtoms/Scattering/FlightSize.lean`](../../../PhyslibColdAtoms/Scattering/FlightSize.lean).

## Overview

Two pairs that fly through the same pulses keep their scalar product, so what is true of the ends of two flights, such as how far they are apart, is true of their starts. This is how a statement about the counts after the
pulses becomes one about vectors at the start, where the settings of the two atoms can be compared.

## Key results

* `Lasers.Moves.sizeOf₂_eq` : **the number of atoms in all states together stays the same.**
* `PairPulses.add`, `PairPulses.sub` : flights add up.
* `PairPulses.inner_eq` : **a flight keeps the scalar product** of two pairs.

## Hypotheses

Those of `Lasers.Sound`.

### `PhyslibColdAtoms.Scattering.Lasers.Moves.sizeOf₂_eq`

**The number of atoms in all states together stays the same.**

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Moves.sizeOf₂_eq.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B)
  (hH : L.Hermitian) {T s₀ s₁ : ℝ} {a : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (ha : L.Moves T s₀ s₁ a) {s : ℝ} (hs : s ∈ Set.Icc s₀ s₁) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (a s) = PhyslibColdAtoms.Scattering.sizeOf₂ (a s₀)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hH : L.Hermitian`
- `ha : L.Moves T s₀ s₁ a`
- `hs : s ∈ Set.Icc s₀ s₁`

### `PhyslibColdAtoms.Scattering.sizeOf₂_sq`

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_sq.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (a : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.sizeOf₂ a ^ 2 = ∑ i, ‖a i‖ ^ 2
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.asVector`

The amplitudes of a pair as one vector, with the scalar product in the mean square.

```lean
def PhyslibColdAtoms.Scattering.asVector.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  (a : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PiLp 2 fun x => ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def asVector (a : ι → Packet S) : PiLp 2 fun _ : ι => Packet S := WithLp.toLp 2 a
```

### `PhyslibColdAtoms.Scattering.norm_asVector`

```lean
theorem PhyslibColdAtoms.Scattering.norm_asVector.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (a : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ‖PhyslibColdAtoms.Scattering.asVector a‖ = PhyslibColdAtoms.Scattering.sizeOf₂ a
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.asVector_add`

```lean
theorem PhyslibColdAtoms.Scattering.asVector_add.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  (a b : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.asVector (a + b) =
    PhyslibColdAtoms.Scattering.asVector a + PhyslibColdAtoms.Scattering.asVector b
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.asVector_sub`

```lean
theorem PhyslibColdAtoms.Scattering.asVector_sub.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  (a b : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.asVector (a - b) =
    PhyslibColdAtoms.Scattering.asVector a - PhyslibColdAtoms.Scattering.asVector b
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.inner_asVector`

The scalar product from the sizes.

```lean
theorem PhyslibColdAtoms.Scattering.inner_asVector.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (a b : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  inner ℝ (PhyslibColdAtoms.Scattering.asVector a) (PhyslibColdAtoms.Scattering.asVector b) =
    (PhyslibColdAtoms.Scattering.sizeOf₂ (a + b) ^ 2 -
        PhyslibColdAtoms.Scattering.sizeOf₂ (a - b) ^ 2) /
      4
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.inner_asVector_eq`

The scalar product state by state.

```lean
theorem PhyslibColdAtoms.Scattering.inner_asVector_eq.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (a b : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  inner ℝ (PhyslibColdAtoms.Scattering.asVector a) (PhyslibColdAtoms.Scattering.asVector b) =
    (∑ i, inner ℂ (a i) (b i)).re
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.PairPulses.smul`

```lean
theorem PhyslibColdAtoms.Scattering.PairPulses.smul.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {t t' σ ρ₀ ρ₁ : ℝ}
  {a b :
    ℝ → ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))}
  (h : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b) (c : ℂ) :
  PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ (c • a) (c • b)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b`

### `PhyslibColdAtoms.Scattering.PairPulses.add`

**Flights add up.**

```lean
theorem PhyslibColdAtoms.Scattering.PairPulses.add.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {t t' σ ρ₀ ρ₁ : ℝ}
  {a b a' b' :
    ℝ → ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))}
  (h : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b)
  (h' : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a' b') :
  PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ (a + a') (b + b')
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b`
- `h' : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a' b'`

### `PhyslibColdAtoms.Scattering.PairPulses.sub`

```lean
theorem PhyslibColdAtoms.Scattering.PairPulses.sub.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {t t' σ ρ₀ ρ₁ : ℝ}
  {a b a' b' :
    ℝ → ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))}
  (h : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b)
  (h' : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a' b') :
  PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ (a - a') (b - b')
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b`
- `h' : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a' b'`

### `PhyslibColdAtoms.Scattering.PairPulses.size_eq`

**A pair loses no atoms** in the pulses.

```lean
theorem PhyslibColdAtoms.Scattering.PairPulses.size_eq.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {t t' σ ρ₀ ρ₁ : ℝ}
  {a b :
    ℝ → ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))}
  {A B A' B' : ℝ} (hM₁ : M₁.OneAtom A B) (hN₁ : N₁.OneAtom A B) (hM₂ : M₂.OneAtom A' B')
  (hN₂ : N₂.OneAtom A' B') (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁)
  (h : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (b ρ₁) = PhyslibColdAtoms.Scattering.sizeOf₂ (a 0)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `hM₁ : M₁.OneAtom A B`
- `hN₁ : N₁.OneAtom A B`
- `hM₂ : M₂.OneAtom A' B'`
- `hN₂ : N₂.OneAtom A' B'`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ₁`
- `h : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b`

### `PhyslibColdAtoms.Scattering.PairPulses.inner_eq`

**A flight keeps the scalar product** of two pairs.

```lean
theorem PhyslibColdAtoms.Scattering.PairPulses.inner_eq.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {t t' σ ρ₀ ρ₁ : ℝ}
  {a b a' b' :
    ℝ → ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))}
  {A B A' B' : ℝ} (hM₁ : M₁.OneAtom A B) (hN₁ : N₁.OneAtom A B) (hM₂ : M₂.OneAtom A' B')
  (hN₂ : N₂.OneAtom A' B') (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁)
  (h : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b)
  (h' : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a' b') :
  inner ℝ (PhyslibColdAtoms.Scattering.asVector (b ρ₁))
      (PhyslibColdAtoms.Scattering.asVector (b' ρ₁)) =
    inner ℝ (PhyslibColdAtoms.Scattering.asVector (a 0))
      (PhyslibColdAtoms.Scattering.asVector (a' 0))
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `hM₁ : M₁.OneAtom A B`
- `hN₁ : N₁.OneAtom A B`
- `hM₂ : M₂.OneAtom A' B'`
- `hN₂ : N₂.OneAtom A' B'`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ₁`
- `h : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b`
- `h' : PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a' b'`

### `PhyslibColdAtoms.Scattering.exists_pairPulses`

Every start has a flight.

```lean
theorem PhyslibColdAtoms.Scattering.exists_pairPulses.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {M₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {M₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {t t' σ ρ₀ ρ₁ A B A' B' : ℝ}
  (hM₁ : M₁.OneAtom A B) (hN₁ : N₁.OneAtom A B) (hM₂ : M₂.OneAtom A' B') (hN₂ : N₂.OneAtom A' B')
  (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ₁)
  (x : ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) :
  ∃ a b, PhyslibColdAtoms.Scattering.PairPulses M₁ N₁ M₂ N₂ t t' σ ρ₀ ρ₁ a b ∧ a 0 = x
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `hM₁ : M₁.OneAtom A B`
- `hN₁ : N₁.OneAtom A B`
- `hM₂ : M₂.OneAtom A' B'`
- `hN₂ : N₂.OneAtom A' B'`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ₁`
