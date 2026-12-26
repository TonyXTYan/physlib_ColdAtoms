# Couplings that act on the flight between the pulses

Module `PhyslibColdAtoms.Scattering.FieldFlight`, source [`PhyslibColdAtoms/Scattering/FieldFlight.lean`](../../../PhyslibColdAtoms/Scattering/FieldFlight.lean).

## Overview

The files on light so far take an atom in the quantum field during the two pulses, and a free atom on the long flight between them. But the field is there at all times. This file lets couplings act on the way too, as long as they are the same at all places. Then they don't change the momentum of the atom in the frame of its state, and
the amplitudes follow one matrix for each momentum exactly.

## Key results

* `Lasers.Everywhere`, `Lasers.Everywhere.moves` : couplings that are the same everywhere, and their exact motion.
* `WayPulses` : a pair that flies through both pulses, with couplings on the way between them. `exists_wayPulses` : every start has such a flight.
* `way_le` : the way takes the two states of the ideal pulses where the free flight takes them, up to a common phase and a small error.
* `way_flight_le` : **after both pulses the pair is within `(2 (z₁ + z₂) + 4 (w₁ + w₂) + 4 (y₁ + y₂)) ‖f‖ + 2 nearCost` of the ideal one.**

## Hypotheses

Those of `NearFlightTime` for the pulses. On the way the couplings of each atom are the same everywhere, and they change its two states by at most `y₁` or `y₂` (`IdleWay`). There is no force between the two atoms.

## A. Couplings that are the same everywhere

### `PhyslibColdAtoms.Scattering.Lasers.Everywhere`

**Couplings that are the same at all places.** They don't change the momentum of the atom.

```lean
def PhyslibColdAtoms.Scattering.Lasers.Everywhere.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  (L : PhyslibColdAtoms.Scattering.Lasers ι S) : Prop
```

Definition:

```lean
def Lasers.Everywhere (L : Lasers ι S) : Prop := ∀ i j, ∃ c : ℂ, ∀ v, L.profile i j v = c
```

### `PhyslibColdAtoms.Scattering.atPlace_const`

A constant function of the place is a number.

```lean
theorem PhyslibColdAtoms.Scattering.atPlace_const.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] (c : ℂ) (T : ℝ)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.atPlace (fun x => c) T) f = c • f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.Lasers.Everywhere.moves`

**Then the amplitudes follow one matrix for each momentum exactly**, without any error of the place.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Everywhere.moves.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] [DecidableEq ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ}
  {u : S → S} {T s₀ s₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ} (same : L.Everywhere) (hL : L.Regular A B)
  (hA : 0 ≤ A) (cu : Measurable u) (h : L.Turns u s₀ s₁ W)
  (F : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  L.Moves T s₀ s₁ fun s => PhyslibColdAtoms.Scattering.turned (W s) F
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `same : L.Everywhere`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `cu : Measurable u`
- `h : L.Turns u s₀ s₁ W`

### `PhyslibColdAtoms.Scattering.Lasers.Everywhere.eq_turned`

Every motion is of this kind.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Everywhere.eq_turned.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] [DecidableEq ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ}
  {u : S → S} {T s₀ s₁ : ℝ} {W : ℝ → S → Matrix ι ι ℂ} (same : L.Everywhere) (hL : L.Regular A B)
  (hA : 0 ≤ A) (cu : Measurable u) (h : L.Turns u s₀ s₁ W) (W0 : ∀ (κ : S), W s₀ κ = 1)
  (hs : s₀ ≤ s₁) {c : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} (hc : L.Moves T s₀ s₁ c) :
  c s₁ = PhyslibColdAtoms.Scattering.turned (W s₁) (c s₀)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `same : L.Everywhere`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `cu : Measurable u`
- `h : L.Turns u s₀ s₁ W`
- `W0 : ∀ (κ : S), W s₀ κ = 1`
- `hs : s₀ ≤ s₁`
- `hc : L.Moves T s₀ s₁ c`

## B. A pair on the way

### `PhyslibColdAtoms.Scattering.WayPulses`

**A pair flies through a mirror pulse and a splitting pulse, with couplings also on the way between them**: during the mirror pulses (`a`), on the way (`c`), from the end of the mirror pulses at `σ` to the start `t + ρ₀` of the splitting pulses, and during these (`b`). `F₁` and `F₂` are the couplings on the way.
The time is counted from the start of the mirror pulses.

```lean
structure PhyslibColdAtoms.Scattering.WayPulses.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] (M₁ F₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁)
  (M₂ F₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂) (t t' σ ρ₀ ρ₁ : ℝ)
  (a c b :
    ℝ → ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) :
  Prop
```

Definition:

```lean
structure WayPulses (M₁ F₁ N₁ : Lasers ι₁ S₁) (M₂ F₂ N₂ : Lasers ι₂ S₂) (t t' σ ρ₀ ρ₁ : ℝ) (a c b : ℝ → ι₁ × ι₂ → Packet (Both S₁ S₂)) : Prop where
  mirror : (pairLasers M₁ M₂).Moves t 0 σ a
  way : (pairLasers F₁ F₂).Moves t σ (t + ρ₀) c
  meet : c σ = a σ
  split : (pairLasers N₁ N₂).Moves t' ρ₀ ρ₁ b
  flight : ∀ n, b ρ₀ n = mult (fun κ => ph (-(t * (pairLasers M₁ M₂).energy n κ))) (c (t + ρ₀) n)
```

### `PhyslibColdAtoms.Scattering.exists_wayPulses`

**Every start has such a flight.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_wayPulses.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂]
  [DecidableEq ι₁] [DecidableEq ι₂] {M₁ F₁ N₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {M₂ F₂ N₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {A B A' B' A'' B'' : ℝ}
  (m : (PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).Sound A B)
  (f : (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Sound A' B')
  (n : (PhyslibColdAtoms.Scattering.pairLasers N₁ N₂).Sound A'' B'') {t t' σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ)
  (hρ : ρ₀ ≤ ρ') (ht : σ ≤ t + ρ₀)
  (x : ι₁ × ι₂ → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))) :
  ∃ a c b, PhyslibColdAtoms.Scattering.WayPulses M₁ F₁ N₁ M₂ F₂ N₂ t t' σ ρ₀ ρ' a c b ∧ a 0 = x
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `m : (PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).Sound A B`
- `f : (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Sound A' B'`
- `n : (PhyslibColdAtoms.Scattering.pairLasers N₁ N₂).Sound A'' B''`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`
- `ht : σ ≤ t + ρ₀`

### `PhyslibColdAtoms.Scattering.pairLasers_everywhere`

```lean
theorem PhyslibColdAtoms.Scattering.pairLasers_everywhere.{u_1, u_2, u_3, u_4} {S₁ : Type u_1}
  {S₂ : Type u_2} {ι₁ : Type u_3} {ι₂ : Type u_4} [DecidableEq ι₁] [DecidableEq ι₂]
  {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂}
  (h₁ : L₁.Everywhere) (h₂ : L₂.Everywhere) :
  (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Everywhere
```

Hypotheses:

- `h₁ : L₁.Everywhere`
- `h₂ : L₂.Everywhere`

### `PhyslibColdAtoms.Scattering.turned_add`

```lean
theorem PhyslibColdAtoms.Scattering.turned_add.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] (W : S → Matrix ι ι ℂ)
  (x y : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.turned W (x + y) =
    PhyslibColdAtoms.Scattering.turned W x + PhyslibColdAtoms.Scattering.turned W y
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.turned_smul`

```lean
theorem PhyslibColdAtoms.Scattering.turned_smul.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] (W : S → Matrix ι ι ℂ) (c : ℂ)
  (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.turned W (c • x) = c • PhyslibColdAtoms.Scattering.turned W x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.turned_sum`

```lean
theorem PhyslibColdAtoms.Scattering.turned_sum.{u_1, u_2, u_3} {S : Type u_1} {ι : Type u_2} {β : Type u_3}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] [Fintype β] (W : S → Matrix ι ι ℂ)
  (x : β → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.turned W (∑ b, x b) = ∑ b, PhyslibColdAtoms.Scattering.turned W (x b)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.branchSum_zero`

Parts that have no phases of their own.

```lean
theorem PhyslibColdAtoms.Scattering.branchSum_zero.{u_1, u_2, u_3} {S : Type u_1} {ι : Type u_2}
  {β : Type u_3} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S] [Fintype β]
  (G : β → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.branchSum (fun x x_1 => 0) G = ∑ b, G b
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.sizeOf₂_split_le`

A map that keeps the number of atoms, on a state that is near one that it hardly changes.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_split_le.{u_1} {ι : Type u_1} [Fintype ι]
  {V :
    (ι →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))) →
      ι →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (add :
    ∀
      (x y :
        ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))),
      V (x + y) = V x + V y)
  (smul :
    ∀ (c : ℂ)
      (x :
        ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))),
      V (c • x) = c • V x)
  (size :
    ∀
      (x :
        ι →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))),
      PhyslibColdAtoms.Scattering.sizeOf₂ (V x) ≤ PhyslibColdAtoms.Scattering.sizeOf₂ x)
  (c x y :
    ι →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {γ₀ γ : ℂ} (g₀ : ‖γ₀‖ = 1) (g : ‖γ‖ = 1) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (V c - (γ₀ * γ) • (x + y)) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (c - γ₀ • (x + y)) +
      (2 * PhyslibColdAtoms.Scattering.sizeOf₂ x +
        PhyslibColdAtoms.Scattering.sizeOf₂ (V y - γ • y))
```

Hypotheses:

- `add : ∀ (x y : ι → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))), V (x + y) = V x + V y`
- `smul : ∀ (c : ℂ) (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))), V (c • x) = c • V x`
- `size : ∀ (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))), PhyslibColdAtoms.Scattering.sizeOf₂ (V x) ≤ PhyslibColdAtoms.Scattering.sizeOf₂ x`
- `g₀ : ‖γ₀‖ = 1`
- `g : ‖γ‖ = 1`

### `PhyslibColdAtoms.Scattering.way_part_le`

The state `y₀` alone, with the matrices of the way for each of its parts.

```lean
theorem PhyslibColdAtoms.Scattering.way_part_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂]
  {W :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
  (tW :
    ∀ (a : Fin 2 × Fin 2) (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      PhyslibColdAtoms.Scattering.Tame fun κ => W a κ i j)
  (same :
    ∀ (a : Fin 2 × Fin 2)
      (x :
        (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))),
      PhyslibColdAtoms.Scattering.turned (W a) x = PhyslibColdAtoms.Scattering.turned (W 0) x)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {γ : ℂ} {z : ℝ} (z0 : 0 ≤ z)
  (near :
    ∀ (a : Fin 2 × Fin 2),
      ∀ κ ∈ D,
        ‖WithLp.toLp 2 fun j =>
              W a κ j (PhyslibColdAtoms.Scattering.rung₂ a) -
                γ * PhyslibColdAtoms.Scattering.liftRung 1 a j‖ ≤
          z)
  {y₀ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hy :
    ∀ (a : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(y₀ a) κ = 0) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (PhyslibColdAtoms.Scattering.turned (W 0) (PhyslibColdAtoms.Scattering.extend y₀) -
        γ • PhyslibColdAtoms.Scattering.extend y₀) ≤
    z * ∑ a, ‖y₀ a‖
```

Hypotheses:

- `tW : ∀ (a : Fin 2 × Fin 2) (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame fun κ => W a κ i j`
- `same : ∀ (a : Fin 2 × Fin 2) (x : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3))), PhyslibColdAtoms.Scattering.turned (W a) x = PhyslibColdAtoms.Scattering.turned (W 0) x`
- `z0 : 0 ≤ z`
- `near : ∀ (a : Fin 2 × Fin 2), ∀ κ ∈ D, ‖WithLp.toLp 2 fun j => W a κ j (PhyslibColdAtoms.Scattering.rung₂ a) - γ * PhyslibColdAtoms.Scattering.liftRung 1 a j‖ ≤ z`
- `hy : ∀ (a : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(y₀ a) κ = 0`

### `PhyslibColdAtoms.Scattering.way_le`

**The two states of an ideal pulse on the way**, with couplings that hardly change them: `z` bounds by how much, up to a common phase `γ`. `y₀` is close to the state `x₀` of the pair and has its momenta in the window.

```lean
theorem PhyslibColdAtoms.Scattering.way_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂]
  {F₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {F₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  {A B : ℝ} (S : (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Sound A B) (e₁ : F₁.Everywhere)
  (e₂ : F₂.Everywhere) (H₂ : F₂.Hermitian) (d₁ : ∀ (i : Fin 2 ⊕ ρ₁) (s : ℝ), F₁.strength i i s = 0)
  (d₂ : ∀ (i : Fin 2 ⊕ ρ₂) (s : ℝ), F₂.strength i i s = 0) {T s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {γ₁ γ₂ : ℂ} (g₁ : ‖γ₁‖ = 1) (g₂ : ‖γ₂‖ = 1)
  {z₁ z₂ : ℝ} (z0 : 0 ≤ z₁ + z₂)
  (n₁ :
    ∀ (a : Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal F₁ (fun x x_1 => 1) (fun x => 0) s₀ s₁ D₁ a γ₁ z₁)
  (n₂ :
    ∀ (a : Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal F₂ (fun x x_1 => 1) (fun x => 0) s₀ s₁ D₂ a γ₂ z₂)
  {c :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hc : (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Moves T s₀ s₁ c)
  (x₀ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {y₀ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hy :
    ∀ (a : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(y₀ a) κ = 0)
  {γ₀ : ℂ} (g₀ : ‖γ₀‖ = 1) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (c s₁ - (γ₀ * (γ₁ * γ₂)) • PhyslibColdAtoms.Scattering.extend x₀) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (c s₀ - γ₀ • PhyslibColdAtoms.Scattering.extend x₀) +
        2 * PhyslibColdAtoms.Scattering.sizeOf₂ (x₀ - y₀) +
      (z₁ + z₂) * ∑ a, ‖y₀ a‖
```

Hypotheses:

- `S : (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Sound A B`
- `e₁ : F₁.Everywhere`
- `e₂ : F₂.Everywhere`
- `H₂ : F₂.Hermitian`
- `d₁ : ∀ (i : Fin 2 ⊕ ρ₁) (s : ℝ), F₁.strength i i s = 0`
- `d₂ : ∀ (i : Fin 2 ⊕ ρ₂) (s : ℝ), F₂.strength i i s = 0`
- `hs : s₀ ≤ s₁`
- `g₁ : ‖γ₁‖ = 1`
- `g₂ : ‖γ₂‖ = 1`
- `z0 : 0 ≤ z₁ + z₂`
- `n₁ : ∀ (a : Fin 2), PhyslibColdAtoms.Scattering.NearIdeal F₁ (fun x x_1 => 1) (fun x => 0) s₀ s₁ D₁ a γ₁ z₁`
- `n₂ : ∀ (a : Fin 2), PhyslibColdAtoms.Scattering.NearIdeal F₂ (fun x x_1 => 1) (fun x => 0) s₀ s₁ D₂ a γ₂ z₂`
- `hc : (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Moves T s₀ s₁ c`
- `hy : ∀ (a : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(y₀ a) κ = 0`
- `g₀ : ‖γ₀‖ = 1`

## C. Both pulses and the way between them

### `PhyslibColdAtoms.Scattering.branchSum_off`

Parts in a window add up to a state in the window.

```lean
theorem PhyslibColdAtoms.Scattering.branchSum_off.{u_1, u_2, u_3} {S : Type u_1} {ι : Type u_2}
  {β : Type u_3} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S] [Fintype β] [DecidableEq ι] {θ : β → S → ℝ}
  (mθ : ∀ (b : β), Measurable (θ b)) (i : β → ι) {g : β → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  {D : Set S} (hg : ∀ (b : β), ∀ᵐ (κ : S), κ ∉ D → ↑↑(g b) κ = 0) (j : ι) :
  ∀ᵐ (κ : S),
    κ ∉ D → ↑↑(PhyslibColdAtoms.Scattering.branchSum θ (fun b => Pi.single (i b) (g b)) j) κ = 0
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mθ : ∀ (b : β), Measurable (θ b)`
- `hg : ∀ (b : β), ∀ᵐ (κ : S), κ ∉ D → ↑↑(g b) κ = 0`

### `PhyslibColdAtoms.Scattering.sum_branchSum_le`

The parts have at least the size of their sum.

```lean
theorem PhyslibColdAtoms.Scattering.sum_branchSum_le.{u_1, u_2, u_3} {S : Type u_1} {ι : Type u_2}
  {β : Type u_3} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S] [Fintype β] [DecidableEq ι] [Fintype ι] {θ : β → S → ℝ}
  (mθ : ∀ (b : β), Measurable (θ b)) (i : β → ι) (g : β → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ∑ j, ‖PhyslibColdAtoms.Scattering.branchSum θ (fun b => Pi.single (i b) (g b)) j‖ ≤ ∑ b, ‖g b‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mθ : ∀ (b : β), Measurable (θ b)`

### `PhyslibColdAtoms.Scattering.WayLasers`

**What acts on an atom on the way between the pulses.** It is the same at all places.

```lean
structure PhyslibColdAtoms.Scattering.WayLasers {ρ₁ : Type} [Fintype ρ₁]
  (F : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3) : Prop
```

Definition:

```lean
structure WayLasers (F : Lasers (Fin 2 ⊕ ρ₁) Space3) : Prop where
  one : ∃ M B, F.OneAtom M B
  same : F.Everywhere
```

### `PhyslibColdAtoms.Scattering.IdleWay`

**On the way the two states of the ideal pulses change by at most `z`**, for the momenta in `D₁` and up to a common phase. The way takes the time from `s₀` to `s₁`.

```lean
def PhyslibColdAtoms.Scattering.IdleWay {ρ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁]
  (F : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3)
  (D₁ : Set PhyslibColdAtoms.Scattering.Space3) (s₀ s₁ z : ℝ) : Prop
```

Definition:

```lean
def IdleWay (F : Lasers (Fin 2 ⊕ ρ₁) Space3) (D₁ : Set Space3) (s₀ s₁ z : ℝ) : Prop := ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ a, NearIdeal F (fun _ _ => 1) (fun _ => 0) s₀ s₁ D₁ a γ z
```

### `PhyslibColdAtoms.Scattering.before_flight`

Two states with a free flight between them, and a third one near the later state, taken back to the earlier time.

```lean
theorem PhyslibColdAtoms.Scattering.before_flight.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] [Fintype ι] {θ : ι → S → ℝ} (mθ : ∀ (i : ι), Measurable (θ i))
  {x y X : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h :
    ∀ (i : ι),
      y i =
        (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ i κ)) (x i))
  {D : Set S} (hX : ∀ (i : ι), ∀ᵐ (κ : S), κ ∉ D → ↑↑(X i) κ = 0) :
  ∃ x',
    PhyslibColdAtoms.Scattering.sizeOf₂ (x - x') = PhyslibColdAtoms.Scattering.sizeOf₂ (y - X) ∧
      (∀ (i : ι), ‖x' i‖ = ‖X i‖) ∧ ∀ (i : ι), ∀ᵐ (κ : S), κ ∉ D → ↑↑(x' i) κ = 0
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mθ : ∀ (i : ι), Measurable (θ i)`
- `h : ∀ (i : ι), y i = (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ i κ)) (x i)`
- `hX : ∀ (i : ι), ∀ᵐ (κ : S), κ ∉ D → ↑↑(X i) κ = 0`

### `PhyslibColdAtoms.Scattering.after_way`

The free phase of the flight does the same to both motions.

```lean
theorem PhyslibColdAtoms.Scattering.after_way {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {M₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {M₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  (cE :
    ∀ (n : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      Measurable ((PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy n))
  (u₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a)
  (u₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a) {t σ ρ₀ ρ' φ₁ φ₂ : ℝ}
  {a₂ b₂' :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂')
  {c b :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hb :
    ∀ (n : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      b n =
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph
              (-(t * (PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy n κ)))
          (c n))
  (γ : ℂ) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (b - γ • PhyslibColdAtoms.Scattering.extend (b₂' ρ₀)) =
    PhyslibColdAtoms.Scattering.sizeOf₂ (c - γ • PhyslibColdAtoms.Scattering.extend (a₂ σ))
```

Hypotheses:

- `cE : ∀ (n : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable ((PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy n)`
- `u₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a`
- `u₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a`
- `h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂'`
- `hb : ∀ (n : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), b n = (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy n κ))) (c n)`

### `PhyslibColdAtoms.Scattering.way_between_le`

**From the end of the mirror pulses to the start of the splitting pulses.** `X` is the sum of the parts of the pair after ideal mirror pulses.

```lean
theorem PhyslibColdAtoms.Scattering.way_between_le {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {M₁ N₁ F₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {M₂ N₂ F₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  (cE :
    ∀ (n : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      Measurable ((PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy n))
  (mE : ∀ (i : Fin 2 × Fin 2), Measurable ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i))
  (u₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a)
  (u₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a)
  (e₁ : PhyslibColdAtoms.Scattering.WayLasers F₁) (e₂ : PhyslibColdAtoms.Scattering.WayLasers F₂)
  {t σ ρ₀ ρ' y₁ y₂ φ₁ φ₂ : ℝ} (hs : σ ≤ t + ρ₀) {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  (y0 : 0 ≤ y₁ + y₂) {γ₁ γ₂ : ℂ} (g₁ : ‖γ₁‖ = 1) (g₂ : ‖γ₂‖ = 1)
  (r₁ :
    ∀ (a : Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal F₁ (fun x x_1 => 1) (fun x => 0) σ (t + ρ₀) D₁ a γ₁ y₁)
  (r₂ :
    ∀ (a : Fin 2),
      PhyslibColdAtoms.Scattering.NearIdeal F₂ (fun x x_1 => 1) (fun x => 0) σ (t + ρ₀) D₂ a γ₂ y₂)
  {a₂ b₂' :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂')
  {a c b :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hab : PhyslibColdAtoms.Scattering.WayPulses M₁ F₁ N₁ M₂ F₂ N₂ t (2 * t) σ ρ₀ ρ' a c b)
  {X :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hX :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ {κ | WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂} → ↑↑(X i) κ = 0)
  {γ₀ : ℂ} (g₀ : ‖γ₀‖ = 1) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (b ρ₀ - (γ₀ * (γ₁ * γ₂)) • PhyslibColdAtoms.Scattering.extend (b₂' ρ₀)) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (a σ - γ₀ • PhyslibColdAtoms.Scattering.extend (a₂ σ)) +
        2 * PhyslibColdAtoms.Scattering.sizeOf₂ (b₂' ρ₀ - X) +
      (y₁ + y₂) * ∑ i, ‖X i‖
```

Hypotheses:

- `cE : ∀ (n : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable ((PhyslibColdAtoms.Scattering.pairLasers M₁ M₂).energy n)`
- `mE : ∀ (i : Fin 2 × Fin 2), Measurable ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i)`
- `u₁ : ∀ (a : Fin 2), M₁.energy (Sum.inl a) = A₁.energy a`
- `u₂ : ∀ (a : Fin 2), M₂.energy (Sum.inl a) = A₂.energy a`
- `e₁ : PhyslibColdAtoms.Scattering.WayLasers F₁`
- `e₂ : PhyslibColdAtoms.Scattering.WayLasers F₂`
- `hs : σ ≤ t + ρ₀`
- `y0 : 0 ≤ y₁ + y₂`
- `g₁ : ‖γ₁‖ = 1`
- `g₂ : ‖γ₂‖ = 1`
- `r₁ : ∀ (a : Fin 2), PhyslibColdAtoms.Scattering.NearIdeal F₁ (fun x x_1 => 1) (fun x => 0) σ (t + ρ₀) D₁ a γ₁ y₁`
- `r₂ : ∀ (a : Fin 2), PhyslibColdAtoms.Scattering.NearIdeal F₂ (fun x x_1 => 1) (fun x => 0) σ (t + ρ₀) D₂ a γ₂ y₂`
- `h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂'`
- `hab : PhyslibColdAtoms.Scattering.WayPulses M₁ F₁ N₁ M₂ F₂ N₂ t (2 * t) σ ρ₀ ρ' a c b`
- `hX : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ {κ | WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂} → ↑↑(X i) κ = 0`
- `g₀ : ‖γ₀‖ = 1`

### `PhyslibColdAtoms.Scattering.way_total`

The sum of all errors.

```lean
theorem PhyslibColdAtoms.Scattering.way_total {K : PhyslibColdAtoms.Scattering.FlightNumbers}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (b₁ : K.Bound A) (o : K.Ordered) (N0 : 0 ≤ K.N)
  (V0 : 0 ≤ K.V) {t lam d z w y T x J : ℝ} (J0 : 0 ≤ J) (ht : 0 < t) (l0 : 0 ≤ lam) (d0 : 0 ≤ d)
  (sA : 0 ≤ K.mirrorAll) (sB : 0 ≤ K.splitAll) (z0 : 0 ≤ z) (hx : x ≤ 2 * T) :
  z * x +
            (2 * d +
              K.σ *
                ((J + 2) *
                  (8 * K.a *
                    PhyslibColdAtoms.Scattering.placeRate K.m K.n K.r K.N
                      (K.V + 4 * K.r * K.q * K.N) K.τ K.mirrorAll t lam))) +
          2 *
            (d +
              K.σ *
                (16 * K.a *
                  PhyslibColdAtoms.Scattering.placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N)
                    K.τ K.mirrorAll t lam)) +
        y * (4 * T) +
      (4 * w * T +
        (2 *
            (d +
              K.σ *
                (16 * K.a *
                  PhyslibColdAtoms.Scattering.placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N)
                    K.τ K.mirrorAll t lam)) +
          (K.ρ₁ - K.ρ₀) *
            ((J + 2) *
              (32 * K.a *
                PhyslibColdAtoms.Scattering.placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N)
                  K.τ K.splitAll (2 * t) (lam + K.mirrorAll * K.N / (2 * t)))))) ≤
    (2 * z + 4 * w + 4 * y) * T +
      2 *
        (4 * d +
          8 * K.a * (J + 6) * (K.σ + 4 * (K.ρ₁ - K.ρ₀)) *
            PhyslibColdAtoms.Scattering.placeRate K.m K.n K.r K.N (K.V + 4 * K.r * K.q * K.N) K.τ
              K.slopeAll t lam)
```

Hypotheses:

- `b₁ : K.Bound A`
- `o : K.Ordered`
- `N0 : 0 ≤ K.N`
- `V0 : 0 ≤ K.V`
- `J0 : 0 ≤ J`
- `ht : 0 < t`
- `l0 : 0 ≤ lam`
- `d0 : 0 ≤ d`
- `sA : 0 ≤ K.mirrorAll`
- `sB : 0 ≤ K.splitAll`
- `z0 : 0 ≤ z`
- `hx : x ≤ 2 * T`

### `PhyslibColdAtoms.Scattering.way_flight_le`

**Both pulses and the way between them, after a flight of the time `t`.** Compared with `near_flight_le` the way costs `4 (y₁ + y₂) ‖f‖`, and what is lost because the flight is finite counts twice.

```lean
theorem PhyslibColdAtoms.Scattering.way_flight_le {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {B₁ B₂ : ℝ}
  {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ Unit B₁}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ Unit B₂}
  {K : PhyslibColdAtoms.Scattering.FlightNumbers} (b₁ : K.Bound A₁) (b₂ : K.Bound A₂)
  (o : K.Ordered) (h₁ : K.Cover k₁ ()) (h₂ : K.Cover k₂ ())
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} {z₁ z₂ w₁ w₂ y₁ y₂ : ℝ} (z0 : 0 ≤ z₁ + z₂)
  (w0 : 0 ≤ w₁ + w₂) (y0 : 0 ≤ y₁ + y₂) (i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁)
  (i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂)
  {F₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {F₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  (e₁ : PhyslibColdAtoms.Scattering.WayLasers F₁) (e₂ : PhyslibColdAtoms.Scattering.WayLasers F₂)
  {t lam e d φ₁ φ₂ : ℝ} (ht : 0 < t) (hτ : K.τ ≤ t)
  (r₁ : PhyslibColdAtoms.Scattering.IdleWay F₁ D₁ K.σ (t + K.ρ₀) y₁)
  (r₂ : PhyslibColdAtoms.Scattering.IdleWay F₂ D₂ K.σ (t + K.ρ₀) y₂)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf : K.Wave A₁ A₂ D t lam e f)
  (off :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0)
  {a₂ b₂' :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂')
  (start :
    PhyslibColdAtoms.Scattering.sizeOf₂
        (a₂ 0 - fun i =>
          (PhyslibColdAtoms.Scattering.mult fun κ =>
              PhyslibQuantumMechanics.Bragg.ph
                (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
            (f i)) ≤
      d)
  {a c b :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hab :
    PhyslibColdAtoms.Scattering.WayPulses (k₁.mirror ()) F₁ (k₁.split () φ₁) (k₂.mirror ()) F₂
      (k₂.split () φ₂) t (2 * t) K.σ K.ρ₀ K.ρ₁ a c b)
  (h0 : a 0 = PhyslibColdAtoms.Scattering.extend (a₂ 0)) :
  ∃ γ,
    ‖γ‖ = 1 ∧
      PhyslibColdAtoms.Scattering.sizeOf₂
          (b K.ρ₁ - γ • PhyslibColdAtoms.Scattering.extend (b₂' K.ρ₁)) ≤
        (2 * (z₁ + z₂) + 4 * (w₁ + w₂) + 4 * (y₁ + y₂)) * PhyslibColdAtoms.Scattering.sizeOf₂ f +
          2 * K.nearCost (Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) t lam d
```

Hypotheses:

- `b₁ : K.Bound A₁`
- `b₂ : K.Bound A₂`
- `o : K.Ordered`
- `h₁ : K.Cover k₁ ()`
- `h₂ : K.Cover k₂ ()`
- `z0 : 0 ≤ z₁ + z₂`
- `w0 : 0 ≤ w₁ + w₂`
- `y0 : 0 ≤ y₁ + y₂`
- `i₁ : k₁.Ideal D₁ K.σ K.ρ₀ K.ρ₁ z₁ w₁`
- `i₂ : k₂.Ideal D₂ K.σ K.ρ₀ K.ρ₁ z₂ w₂`
- `e₁ : PhyslibColdAtoms.Scattering.WayLasers F₁`
- `e₂ : PhyslibColdAtoms.Scattering.WayLasers F₂`
- `ht : 0 < t`
- `hτ : K.τ ≤ t`
- `r₁ : PhyslibColdAtoms.Scattering.IdleWay F₁ D₁ K.σ (t + K.ρ₀) y₁`
- `r₂ : PhyslibColdAtoms.Scattering.IdleWay F₂ D₂ K.σ (t + K.ρ₀) y₂`
- `hf : K.Wave A₁ A₂ D t lam e f`
- `off : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), ¬(WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) → ↑↑(f i) κ = 0`
- `h : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t K.σ K.ρ₀ K.ρ₁ φ₁ φ₂ a₂ b₂'`
- `start : PhyslibColdAtoms.Scattering.sizeOf₂ (a₂ 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)) ≤ d`
- `hab : PhyslibColdAtoms.Scattering.WayPulses (k₁.mirror ()) F₁ (k₁.split () φ₁) (k₂.mirror ()) F₂ (k₂.split () φ₂) t (2 * t) K.σ K.ρ₀ K.ρ₁ a c b`
- `h0 : a 0 = PhyslibColdAtoms.Scattering.extend (a₂ 0)`
