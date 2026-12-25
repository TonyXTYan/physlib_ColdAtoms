# What the other rungs cost a pair after both pulses

Module `PhyslibColdAtoms.Scattering.LadderCounts`, source [`PhyslibColdAtoms/Scattering/LadderCounts.lean`](../../../PhyslibColdAtoms/Scattering/LadderCounts.lean).

## Overview

The mirror pulse sends some atoms astray, and the splitting pulse, a long flight later, sends some more astray and acts on the first ones. This file compares the pair on its ladders with the pair in `AtomPlaces`,
whose pulses reach only two states. The quiet lasers of `LadderBeam` are the step between them: their two states are exactly those of `AtomPlaces`.

## Key results

* `FlyingAtom.Careful` : pulses that are gentle against the recoil frequency. `X` bounds the amplitude that one pulse sends astray, and `K` the largest strength times the duration.
* `eventually_quiet_le` : how many atoms quiet lasers send astray, at all times of both pulses.
* `eventually_ladder_close` : **the amplitudes in the two states change by at most the part `30 K X (1 + 2X)` of their size**, long after the collision and for any number of rungs.
* `eventually_ladder_close_all` : on all rungs together they change by at most the part `(30 K + 20) X (1 + 2X)`.
* `exists_ladderFlight`, `LadderFlight.unique` : every start has exactly one flight.

## Hypotheses

Atoms with a Doppler shift of at most the recoil frequency, and pairs that start in the two states of each atom. The number `30` isn't the best. Three things make it larger
than needed: the parts of a pair at different places are added up as if they interfered, a stray atom acts back as if its push never changed its sign, and the four parts of the start are added up in the same way.

### `PhyslibColdAtoms.Scattering.FlyingAtom.Careful`

**Pulses that are gentle against the recoil frequency.** `B` is the largest strength of the beams, `X` bounds the amplitude that goes astray in one pulse, and `K` the
largest strength of a pulse times its duration.

```lean
structure PhyslibColdAtoms.Scattering.FlyingAtom.Careful.{u_1} {ρ₁ : Type u_1}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (rung : ρ₁ → ℤ) (B X K : ℝ) : Prop
```

Definition:

```lean
structure FlyingAtom.Careful (A : FlyingAtom) (rung : ρ₁ → ℤ) (B X K : ℝ) : Prop where
  inj : Function.Injective rung
  ne : ∀ q, rung q ≠ 0 ∧ rung q ≠ 1
  mirror_le : ∀ κ, A.mirrorBeam.strength κ ≤ B
  split_le : ∀ κ, A.splitBeam.strength κ ≤ B
  mirror : ∃ m m', Gentle A.mirror m m' ∧ spill A.mirror B A.recoil m m' ≤ X ∧ B * (m * A.mirror.duration) ≤ K
  split : ∃ m m', Gentle A.split m m' ∧ spill A.split B A.recoil m m' ≤ X ∧ B * (m * A.split.duration) ≤ K
```

### `PhyslibColdAtoms.Scattering.Gentle.nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.Gentle.nonneg {P : PhyslibQuantumMechanics.Bragg.PulseShape} {m m' : ℝ}
  (h : PhyslibColdAtoms.Scattering.Gentle P m m') : 0 ≤ m
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Gentle P m m'`

### `PhyslibColdAtoms.Scattering.switched_quiet`

```lean
theorem PhyslibColdAtoms.Scattering.switched_quiet.{u_1, u_3} {ρ₁ : Type u_1} {S : Type u_3}
  {L : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) S}
  (h : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L.strength i j s) :
  PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L.quiet.strength i j s
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j => L.strength i j s`

### `PhyslibColdAtoms.Scattering.quiet_diagonal`

```lean
theorem PhyslibColdAtoms.Scattering.quiet_diagonal.{u_1, u_3} {ρ₁ : Type u_1} {S : Type u_3}
  (energy : Fin 2 ⊕ ρ₁ → S → ℝ) (rung : ρ₁ → ℤ) (P : PhyslibQuantumMechanics.Bragg.PulseShape)
  (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) (i : Fin 2 ⊕ ρ₁) (s : ℝ) :
  (PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).quiet.strength i i s = 0
```

### `PhyslibColdAtoms.Scattering.one_mul_one`

```lean
theorem PhyslibColdAtoms.Scattering.one_mul_one.{u_3, u_4} {α : Type u_3} {β : Type u_4} [DecidableEq α]
  [DecidableEq β] (x y : α × β) : 1 x.1 y.1 * 1 x.2 y.2 = 1 x y
```

### `PhyslibColdAtoms.Scattering.QuietPair`

The matrix of a pair, one quiet pulse for each of its atoms.

```lean
def PhyslibColdAtoms.Scattering.QuietPair.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2} [DecidableEq ρ₁]
  [DecidableEq ρ₂] (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (X : ℝ)
  (W : Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ) : Prop
```

Definition:

```lean
def QuietPair (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (X : ℝ) (W : Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ) : Prop :=
  ∃ U₁ U₂, QuietMatrix r₁ X U₁ ∧ QuietMatrix r₂ X U₂ ∧ ∀ i j, W i j = U₁ i.1 j.1 * U₂ i.2 j.2
```

### `PhyslibColdAtoms.Scattering.sum_one_le`

One pulse on a pair.

```lean
theorem PhyslibColdAtoms.Scattering.sum_one_le.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2} [Fintype ρ₁]
  [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {X : ℝ}
  {χ₁ w₁ : Fin 2 ⊕ ρ₁ → ℝ} {χ₂ w₂ : Fin 2 ⊕ ρ₂ → ℝ} {α₁ β₁ α₂ β₂ : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.Weighs r₁ X χ₁ w₁ α₁ β₁)
  (h₂ : PhyslibColdAtoms.Scattering.Weighs r₂ X χ₂ w₂ α₂ β₂)
  {W : Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
  (hW : PhyslibColdAtoms.Scattering.QuietPair r₁ r₂ X W) (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
  ∑ j, (χ₁ j.1 * χ₂ j.2) ^ 2 * ‖W j b‖ ^ 2 ≤ (w₁ b.1 * w₂ b.2) ^ 2
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.Weighs r₁ X χ₁ w₁ α₁ β₁`
- `h₂ : PhyslibColdAtoms.Scattering.Weighs r₂ X χ₂ w₂ α₂ β₂`
- `hW : PhyslibColdAtoms.Scattering.QuietPair r₁ r₂ X W`

### `PhyslibColdAtoms.Scattering.sum_two_pulses_le`

Two pulses on a pair, with any phases for the ways between them.

```lean
theorem PhyslibColdAtoms.Scattering.sum_two_pulses_le.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {X : ℝ}
  {χ₁ w₁ : Fin 2 ⊕ ρ₁ → ℝ} {χ₂ w₂ : Fin 2 ⊕ ρ₂ → ℝ} {α₁ β₁ α₂ β₂ : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.Weighs r₁ X χ₁ w₁ α₁ β₁)
  (h₂ : PhyslibColdAtoms.Scattering.Weighs r₂ X χ₂ w₂ α₂ β₂)
  {W : Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
  (hW : PhyslibColdAtoms.Scattering.QuietPair r₁ r₂ X W)
  {W' :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
  (hW' : ∀ (k : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.QuietPair r₁ r₂ X (W' k))
  {p : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℂ} (hp : ∀ (k : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ‖p k‖ = 1)
  (i : Fin 2 × Fin 2) :
  ∑ j,
      (χ₁ j.1 * χ₂ j.2) ^ 2 *
        ‖∑ k, p k * (W' k j k * W k (PhyslibColdAtoms.Scattering.rung₂ i))‖ ^ 2 ≤
    (β₁ * β₂) ^ 2
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.Weighs r₁ X χ₁ w₁ α₁ β₁`
- `h₂ : PhyslibColdAtoms.Scattering.Weighs r₂ X χ₂ w₂ α₂ β₂`
- `hW : PhyslibColdAtoms.Scattering.QuietPair r₁ r₂ X W`
- `hW' : ∀ (k : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.QuietPair r₁ r₂ X (W' k)`
- `hp : ∀ (k : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ‖p k‖ = 1`

### `PhyslibColdAtoms.Scattering.sizeOf₂_parts_le`

The four parts that start, each with functions of the momentum.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_parts_le.{u_1, u_2, u_3} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] {S : Type u_3} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
  {f : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  {χ : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ℝ}
  {m : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → ℂ}
  (hm : ∀ (c j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame (m c j)) {C : ℝ}
  (C0 : 0 ≤ C)
  (hC :
    ∀ (i : Fin 2 × Fin 2),
      ∀ κ ∈ D, ∑ j, χ j ^ 2 * ‖m (PhyslibColdAtoms.Scattering.rung₂ i) j κ‖ ^ 2 ≤ C ^ 2)
  (hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : S), κ ∉ D → ↑↑(f i) κ = 0)
  {a : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (ha :
    ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      a j =
        ∑ c, (PhyslibColdAtoms.Scattering.mult (m c j)) (PhyslibColdAtoms.Scattering.extend f c)) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (PhyslibColdAtoms.Scattering.weighed χ a) ≤
    C * (2 * PhyslibColdAtoms.Scattering.sizeOf₂ f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hm : ∀ (c j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame (m c j)`
- `C0 : 0 ≤ C`
- `hC : ∀ (i : Fin 2 × Fin 2), ∀ κ ∈ D, ∑ j, χ j ^ 2 * ‖m (PhyslibColdAtoms.Scattering.rung₂ i) j κ‖ ^ 2 ≤ C ^ 2`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : S), κ ∉ D → ↑↑(f i) κ = 0`
- `ha : ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), a j = ∑ c, (PhyslibColdAtoms.Scattering.mult (m c j)) (PhyslibColdAtoms.Scattering.extend f c)`

### `PhyslibColdAtoms.Scattering.size_first_le`

**A pair after one quiet pulse**, weighed.

```lean
theorem PhyslibColdAtoms.Scattering.size_first_le.{u_1, u_2, u_3} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {S : Type u_3} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {X : ℝ} {D : Set S} {f : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  {χ₁ w₁ : Fin 2 ⊕ ρ₁ → ℝ} {χ₂ w₂ : Fin 2 ⊕ ρ₂ → ℝ} {α₁ β₁ α₂ β₂ : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.Weighs r₁ X χ₁ w₁ α₁ β₁)
  (h₂ : PhyslibColdAtoms.Scattering.Weighs r₂ X χ₂ w₂ α₂ β₂)
  {W :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      S → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
  (tW :
    ∀ (c i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame fun κ => W c κ i j)
  (hW :
    ∀ (c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      ∀ κ ∈ D, PhyslibColdAtoms.Scattering.QuietPair r₁ r₂ X (W c κ))
  (hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : S), κ ∉ D → ↑↑(f i) κ = 0)
  {θ : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → ℝ}
  (mθ : ∀ (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ b)) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (PhyslibColdAtoms.Scattering.weighed (fun j => χ₁ j.1 * χ₂ j.2)
        (PhyslibColdAtoms.Scattering.branchSum θ fun c =>
          PhyslibColdAtoms.Scattering.turned (W c)
            (Pi.single c (PhyslibColdAtoms.Scattering.extend f c)))) ≤
    α₁ * α₂ * (2 * PhyslibColdAtoms.Scattering.sizeOf₂ f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h₁ : PhyslibColdAtoms.Scattering.Weighs r₁ X χ₁ w₁ α₁ β₁`
- `h₂ : PhyslibColdAtoms.Scattering.Weighs r₂ X χ₂ w₂ α₂ β₂`
- `tW : ∀ (c i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame fun κ => W c κ i j`
- `hW : ∀ (c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ∀ κ ∈ D, PhyslibColdAtoms.Scattering.QuietPair r₁ r₂ X (W c κ)`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : S), κ ∉ D → ↑↑(f i) κ = 0`
- `mθ : ∀ (b : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ b)`

### `PhyslibColdAtoms.Scattering.tame_sum`

```lean
theorem PhyslibColdAtoms.Scattering.tame_sum.{u_3, u_4} {S : Type u_3} [MeasurableSpace S] {ι : Type u_4}
  (u : Finset ι) {m : ι → S → ℂ} (h : ∀ (i : ι), PhyslibColdAtoms.Scattering.Tame (m i)) :
  PhyslibColdAtoms.Scattering.Tame fun κ => ∑ i ∈ u, m i κ
```

Hypotheses:

- `h : ∀ (i : ι), PhyslibColdAtoms.Scattering.Tame (m i)`

### `PhyslibColdAtoms.Scattering.sum_mult`

```lean
theorem PhyslibColdAtoms.Scattering.sum_mult.{u_3, u_4} {S : Type u_3} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_4}
  (u : Finset ι) {m : ι → S → ℂ} (h : ∀ (i : ι), PhyslibColdAtoms.Scattering.Tame (m i))
  (g : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ∑ i ∈ u, (PhyslibColdAtoms.Scattering.mult (m i)) g =
    (PhyslibColdAtoms.Scattering.mult fun κ => ∑ i ∈ u, m i κ) g
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : ∀ (i : ι), PhyslibColdAtoms.Scattering.Tame (m i)`

### `PhyslibColdAtoms.Scattering.size_second_le`

**A pair after two quiet pulses**, weighed.

```lean
theorem PhyslibColdAtoms.Scattering.size_second_le.{u_1, u_2, u_3} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {S : Type u_3} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {X : ℝ} {D : Set S} {f : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  {χ₁ w₁ : Fin 2 ⊕ ρ₁ → ℝ} {χ₂ w₂ : Fin 2 ⊕ ρ₂ → ℝ} {α₁ β₁ α₂ β₂ : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.Weighs r₁ X χ₁ w₁ α₁ β₁)
  (h₂ : PhyslibColdAtoms.Scattering.Weighs r₂ X χ₂ w₂ α₂ β₂) (b10 : 0 ≤ β₁) (b20 : 0 ≤ β₂)
  {W :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      S → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
  (tW :
    ∀ (c i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame fun κ => W c κ i j)
  (hW :
    ∀ (c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      ∀ κ ∈ D, PhyslibColdAtoms.Scattering.QuietPair r₁ r₂ X (W c κ))
  {W' :
    ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      S → Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ}
  (tW' :
    ∀ (c : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))
      (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame fun κ => W' c κ i j)
  (hW' :
    ∀ (c : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      ∀ κ ∈ D, PhyslibColdAtoms.Scattering.QuietPair r₁ r₂ X (W' c κ))
  (hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : S), κ ∉ D → ↑↑(f i) κ = 0)
  {θ : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → ℝ}
  (mθ : ∀ (b : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ b)) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (PhyslibColdAtoms.Scattering.weighed (fun j => χ₁ j.1 * χ₂ j.2) fun j =>
        ∑ c,
          (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ c κ))
            (PhyslibColdAtoms.Scattering.pathPart W W' (PhyslibColdAtoms.Scattering.extend f) j
              c)) ≤
    β₁ * β₂ * (2 * PhyslibColdAtoms.Scattering.sizeOf₂ f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h₁ : PhyslibColdAtoms.Scattering.Weighs r₁ X χ₁ w₁ α₁ β₁`
- `h₂ : PhyslibColdAtoms.Scattering.Weighs r₂ X χ₂ w₂ α₂ β₂`
- `b10 : 0 ≤ β₁`
- `b20 : 0 ≤ β₂`
- `tW : ∀ (c i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame fun κ => W c κ i j`
- `hW : ∀ (c : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ∀ κ ∈ D, PhyslibColdAtoms.Scattering.QuietPair r₁ r₂ X (W c κ)`
- `tW' : ∀ (c : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) (i j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), PhyslibColdAtoms.Scattering.Tame fun κ => W' c κ i j`
- `hW' : ∀ (c : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ∀ κ ∈ D, PhyslibColdAtoms.Scattering.QuietPair r₁ r₂ X (W' c κ)`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : S), κ ∉ D → ↑↑(f i) κ = 0`
- `mθ : ∀ (b : ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) × (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), Measurable (θ b)`

### `PhyslibColdAtoms.Scattering.norm_extend_sub_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_extend_sub_le.{u_1, u_2, u_3} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] {S : Type u_3} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (x f : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S))
  {θ' : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → S → ℂ} {θ : Fin 2 × Fin 2 → S → ℂ}
  (e : ∀ (i : Fin 2 × Fin 2), θ' (PhyslibColdAtoms.Scattering.rung₂ i) = θ i) :
  ‖PhyslibColdAtoms.Scattering.extend x - fun j =>
        (PhyslibColdAtoms.Scattering.mult (θ' j)) (PhyslibColdAtoms.Scattering.extend f j)‖ ≤
    ‖x - fun i => (PhyslibColdAtoms.Scattering.mult (θ i)) (f i)‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `e : ∀ (i : Fin 2 × Fin 2), θ' (PhyslibColdAtoms.Scattering.rung₂ i) = θ i`

### `PhyslibColdAtoms.Scattering.ladders_regular`

All four pairs of lasers are regular, with the same bounds.

```lean
theorem PhyslibColdAtoms.Scattering.ladders_regular.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ}
  {r₂ : ρ₂ → ℤ} {B X K : ℝ} (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (φ₁ φ₂ : ℝ) :
  ∃ M,
    0 ≤ M ∧
      ((PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).Regular M
            B ∧
          (PhyslibColdAtoms.Scattering.pairLasers (A₁.splitLadder r₁ φ₁)
                (A₂.splitLadder r₂ φ₂)).Regular
            M B) ∧
        (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet
                (A₂.mirrorLadder r₂).quiet).Regular
            M B ∧
          (PhyslibColdAtoms.Scattering.pairLasers (A₁.splitLadder r₁ φ₁).quiet
                (A₂.splitLadder r₂ φ₂).quiet).Regular
            M B
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`

### `PhyslibColdAtoms.Scattering.eventually_quiet_le`

**How many atoms quiet lasers send astray**, at all times of both pulses, long after the collision: the amplitude of the pairs with one atom astray is of the order `X`.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_quiet_le.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (R₁ : 0 < A₁.recoil) (R₂ : 0 < A₂.recoil)
  (X0 : 0 ≤ X)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (hD :
    ∀ κ ∈ D, |A₁.detuning (WithLp.fst κ)| ≤ A₁.recoil ∧ |A₂.detuning (WithLp.snd κ)| ≤ A₂.recoil)
  {φ₁ φ₂ σ ρ₀ ρ' : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
  (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
  (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ')
  (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ')
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(f i) κ = 0)
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {a b :
    ℕ →
      ℝ →
        (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (ha :
    ∀ (n : ℕ),
      (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet
            (A₂.mirrorLadder r₂).quiet).Moves
        (t n) 0 σ (a n))
  (hb :
    ∀ (n : ℕ),
      (PhyslibColdAtoms.Scattering.pairLasers (A₁.splitLadder r₁ φ₁).quiet
            (A₂.splitLadder r₂ φ₂).quiet).Moves
        (2 * t n) ρ₀ ρ' (b n))
  (flight :
    ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
      b n ρ₀ j =
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph
              (-(t n *
                  (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet
                        (A₂.mirrorLadder r₂).quiet).energy
                    j κ)))
          (a n σ j))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a n 0 - fun j =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(t n *
                      (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet
                            (A₂.mirrorLadder r₂).quiet).energy
                        j κ)))
              (PhyslibColdAtoms.Scattering.extend f j)‖)
      Filter.atTop (nhds 0))
  {θ : ℝ} (hθ : 0 < θ) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    (∀ s ∈ Set.Icc 0 σ,
        PhyslibColdAtoms.Scattering.sizeOf₂
              (PhyslibColdAtoms.Scattering.onlyAstray Prod.fst (a n s)) ≤
            √2 * X * √(1 + 2 * X ^ 2) * (2 * PhyslibColdAtoms.Scattering.sizeOf₂ f) + θ ∧
          PhyslibColdAtoms.Scattering.sizeOf₂
              (PhyslibColdAtoms.Scattering.onlyAstray Prod.snd (a n s)) ≤
            √2 * X * √(1 + 2 * X ^ 2) * (2 * PhyslibColdAtoms.Scattering.sizeOf₂ f) + θ) ∧
      ∀ s ∈ Set.Icc ρ₀ ρ',
        PhyslibColdAtoms.Scattering.sizeOf₂
              (PhyslibColdAtoms.Scattering.onlyAstray Prod.fst (b n s)) ≤
            4 * X * (√2 * √(1 + 2 * X ^ 2) + 2 * X) * (2 * PhyslibColdAtoms.Scattering.sizeOf₂ f) +
              θ ∧
          PhyslibColdAtoms.Scattering.sizeOf₂
              (PhyslibColdAtoms.Scattering.onlyAstray Prod.snd (b n s)) ≤
            4 * X * (√2 * √(1 + 2 * X ^ 2) + 2 * X) * (2 * PhyslibColdAtoms.Scattering.sizeOf₂ f) +
              θ
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `R₁ : 0 < A₁.recoil`
- `R₂ : 0 < A₂.recoil`
- `X0 : 0 ≤ X`
- `hD : ∀ κ ∈ D, |A₁.detuning (WithLp.fst κ)| ≤ A₁.recoil ∧ |A₂.detuning (WithLp.snd κ)| ≤ A₂.recoil`
- `h₁ : A₁.mirror.duration ≤ σ`
- `h₂ : A₂.mirror.duration ≤ σ`
- `j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay`
- `j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay`
- `k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ'`
- `k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ'`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `ha : ∀ (n : ℕ), (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).Moves (t n) 0 σ (a n)`
- `hb : ∀ (n : ℕ), (PhyslibColdAtoms.Scattering.pairLasers (A₁.splitLadder r₁ φ₁).quiet (A₂.splitLadder r₂ φ₂).quiet).Moves (2 * t n) ρ₀ ρ' (b n)`
- `flight : ∀ (n : ℕ) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), b n ρ₀ j = (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy j κ))) (a n σ j)`
- `start : Filter.Tendsto (fun n => ‖a n 0 - fun j => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet (A₂.mirrorLadder r₂).quiet).energy j κ))) (PhyslibColdAtoms.Scattering.extend f j)‖) Filter.atTop (nhds 0)`
- `hθ : 0 < θ`

### `PhyslibColdAtoms.Scattering.quiet_energy`

```lean
theorem PhyslibColdAtoms.Scattering.quiet_energy.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2} [DecidableEq ρ₁]
  [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}
  (i : Fin 2 × Fin 2) :
  (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet
          (A₂.mirrorLadder r₂).quiet).energy
      (PhyslibColdAtoms.Scattering.rung₂ i) =
    (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i
```

### `PhyslibColdAtoms.Scattering.exists_quiet_flight`

**Every flight of the two states is part of a flight with quiet lasers.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_quiet_flight.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) {t σ ρ₀ ρ' φ₁ φ₂ : ℝ} (T0 : 0 ≤ σ)
  (R0 : ρ₀ ≤ ρ')
  {a₂ b₂ :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h' : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂) :
  ∃ a' b',
    (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet
            (A₂.mirrorLadder r₂).quiet).Moves
        t 0 σ a' ∧
      (PhyslibColdAtoms.Scattering.pairLasers (A₁.splitLadder r₁ φ₁).quiet
              (A₂.splitLadder r₂ φ₂).quiet).Moves
          (2 * t) ρ₀ ρ' b' ∧
        a' 0 = PhyslibColdAtoms.Scattering.extend (a₂ 0) ∧
          (∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)),
              b' ρ₀ j =
                (PhyslibColdAtoms.Scattering.mult fun κ =>
                    PhyslibQuantumMechanics.Bragg.ph
                      (-(t *
                          (PhyslibColdAtoms.Scattering.pairLasers (A₁.mirrorLadder r₁).quiet
                                (A₂.mirrorLadder r₂).quiet).energy
                            j κ)))
                  (a' σ j)) ∧
            ∀ (i : Fin 2 × Fin 2), b' ρ' (PhyslibColdAtoms.Scattering.rung₂ i) = b₂ ρ' i
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `T0 : 0 ≤ σ`
- `R0 : ρ₀ ≤ ρ'`
- `h' : PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ t σ ρ₀ ρ' φ₁ φ₂ a₂ b₂`

### `PhyslibColdAtoms.Scattering.sizeOf₂_two_le`

The two states of each atom are some of all states.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_two_le.{u_1, u_2, u_3} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] {S : Type u_3} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (y : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.sizeOf₂ fun i => y (PhyslibColdAtoms.Scattering.rung₂ i)) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ y
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.cost_numbers`

The numbers of the two pulses together.

```lean
theorem PhyslibColdAtoms.Scattering.cost_numbers {K X F θ g₁ g₂ x₀ x₁ : ℝ} (K0 : 0 ≤ K) (X0 : 0 ≤ X)
  (X1 : X ≤ 1) (F0 : 0 ≤ F) (θ0 : 0 ≤ θ) (h₁ : g₁ ≤ 2 * K) (h₂ : g₂ ≤ 2 * K)
  (s1 : x₀ ≤ g₁ * (√2 * X * √(1 + 2 * X ^ 2) * (2 * F) + θ))
  (s2 : x₁ ≤ x₀ + g₂ * (4 * X * (√2 * √(1 + 2 * X ^ 2) + 2 * X) * (2 * F) + θ)) :
  x₁ ≤ 30 * (K * X) * (1 + 2 * X) * F + 4 * K * θ
```

Hypotheses:

- `K0 : 0 ≤ K`
- `X0 : 0 ≤ X`
- `X1 : X ≤ 1`
- `F0 : 0 ≤ F`
- `θ0 : 0 ≤ θ`
- `h₁ : g₁ ≤ 2 * K`
- `h₂ : g₂ ≤ 2 * K`
- `s1 : x₀ ≤ g₁ * (√2 * X * √(1 + 2 * X ^ 2) * (2 * F) + θ)`
- `s2 : x₁ ≤ x₀ + g₂ * (4 * X * (√2 * √(1 + 2 * X ^ 2) + 2 * X) * (2 * F) + θ)`

### `PhyslibColdAtoms.Scattering.astray_numbers`

The numbers of the atoms astray.

```lean
theorem PhyslibColdAtoms.Scattering.astray_numbers {X F θ : ℝ} (X0 : 0 ≤ X) (X1 : X ≤ 1) (F0 : 0 ≤ F)
  (θ0 : 0 ≤ θ) :
  √2 * (4 * X * (√2 * √(1 + 2 * X ^ 2) + 2 * X) * (2 * F) + θ) ≤ 20 * X * (1 + 2 * X) * F + 2 * θ
```

Hypotheses:

- `X0 : 0 ≤ X`
- `X1 : X ≤ 1`
- `F0 : 0 ≤ F`
- `θ0 : 0 ≤ θ`

### `PhyslibColdAtoms.Scattering.sizeOf₂_sub_extend_le`

The rungs next to the two states of each atom.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_sub_extend_le.{u_1, u_2, u_3} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] {S : Type u_3} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S]
  (y : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → ↥(PhyslibColdAtoms.Scattering.Packet S)) {C : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.sizeOf₂ (PhyslibColdAtoms.Scattering.onlyAstray Prod.fst y) ≤ C)
  (h₂ :
    PhyslibColdAtoms.Scattering.sizeOf₂ (PhyslibColdAtoms.Scattering.onlyAstray Prod.snd y) ≤ C) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (y - PhyslibColdAtoms.Scattering.extend fun i => y (PhyslibColdAtoms.Scattering.rung₂ i)) ≤
    √2 * C
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h₁ : PhyslibColdAtoms.Scattering.sizeOf₂ (PhyslibColdAtoms.Scattering.onlyAstray Prod.fst y) ≤ C`
- `h₂ : PhyslibColdAtoms.Scattering.sizeOf₂ (PhyslibColdAtoms.Scattering.onlyAstray Prod.snd y) ≤ C`

### `PhyslibColdAtoms.Scattering.eventually_ladder_close_all`

**What the other rungs cost a pair.** `b` are the amplitudes on the whole ladders after both pulses, and `b₂` those of an atom with only the two states. In the two states of each atom they differ by
at most the part `30 K X (1 + 2X)` of the amplitudes, in the mean square, long after the collision and for any number of rungs. On all rungs together they differ by at most the part `(30 K + 20) X (1 + 2X)`.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_ladder_close_all.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (R₁ : 0 < A₁.recoil) (R₂ : 0 < A₂.recoil)
  (X0 : 0 ≤ X) (X1 : X ≤ 1)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (hD :
    ∀ κ ∈ D, |A₁.detuning (WithLp.fst κ)| ≤ A₁.recoil ∧ |A₂.detuning (WithLp.snd κ)| ≤ A₂.recoil)
  {φ₁ φ₂ σ ρ₀ ρ' : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
  (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
  (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ')
  (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ')
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(f i) κ = 0)
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {a b :
    ℕ →
      ℝ →
        (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h :
    ∀ (n : ℕ), PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (b n))
  {a₂ b₂ :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n))
  (same : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (a₂ n 0))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a₂ n 0 - fun i =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(t n * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
              (f i)‖)
      Filter.atTop (nhds 0))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
          b n ρ' (PhyslibColdAtoms.Scattering.rung₂ i) - b₂ n ρ' i) ≤
        30 * (K * X) * (1 + 2 * X) * PhyslibColdAtoms.Scattering.sizeOf₂ f + ε ∧
      PhyslibColdAtoms.Scattering.sizeOf₂ (b n ρ' - PhyslibColdAtoms.Scattering.extend (b₂ n ρ')) ≤
        (30 * K + 20) * X * (1 + 2 * X) * PhyslibColdAtoms.Scattering.sizeOf₂ f + ε
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `R₁ : 0 < A₁.recoil`
- `R₂ : 0 < A₂.recoil`
- `X0 : 0 ≤ X`
- `X1 : X ≤ 1`
- `hD : ∀ κ ∈ D, |A₁.detuning (WithLp.fst κ)| ≤ A₁.recoil ∧ |A₂.detuning (WithLp.snd κ)| ≤ A₂.recoil`
- `h₁ : A₁.mirror.duration ≤ σ`
- `h₂ : A₂.mirror.duration ≤ σ`
- `j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay`
- `j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay`
- `k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ'`
- `k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ'`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (b n)`
- `h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)`
- `same : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (a₂ n 0)`
- `start : Filter.Tendsto (fun n => ‖a₂ n 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)‖) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.eventually_ladder_close`

**What the other rungs cost a pair.** `b` are the amplitudes on the whole ladders after both pulses, and `b₂` those of an atom with only the two states. In the two states of each atom they differ by
at most the part `30 K X (1 + 2X)` of the amplitudes, in the mean square, long after the collision and for any number of rungs.

```lean
theorem PhyslibColdAtoms.Scattering.eventually_ladder_close.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (R₁ : 0 < A₁.recoil) (R₂ : 0 < A₂.recoil)
  (X0 : 0 ≤ X) (X1 : X ≤ 1)
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (hD :
    ∀ κ ∈ D, |A₁.detuning (WithLp.fst κ)| ≤ A₁.recoil ∧ |A₂.detuning (WithLp.snd κ)| ≤ A₂.recoil)
  {φ₁ φ₂ σ ρ₀ ρ' : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
  (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
  (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ')
  (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ')
  {f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))}
  (hf :
    ∀ (i : Fin 2 × Fin 2),
      ∀ᵐ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3),
        κ ∉ D → ↑↑(f i) κ = 0)
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {a b :
    ℕ →
      ℝ →
        (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h :
    ∀ (n : ℕ), PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (b n))
  {a₂ b₂ :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n))
  (same : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (a₂ n 0))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a₂ n 0 - fun i =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(t n * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
              (f i)‖)
      Filter.atTop (nhds 0))
  {ε : ℝ} (hε : 0 < ε) :
  ∀ᶠ (n : ℕ) in Filter.atTop,
    (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
        b n ρ' (PhyslibColdAtoms.Scattering.rung₂ i) - b₂ n ρ' i) ≤
      30 * (K * X) * (1 + 2 * X) * PhyslibColdAtoms.Scattering.sizeOf₂ f + ε
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `R₁ : 0 < A₁.recoil`
- `R₂ : 0 < A₂.recoil`
- `X0 : 0 ≤ X`
- `X1 : X ≤ 1`
- `hD : ∀ κ ∈ D, |A₁.detuning (WithLp.fst κ)| ≤ A₁.recoil ∧ |A₂.detuning (WithLp.snd κ)| ≤ A₂.recoil`
- `h₁ : A₁.mirror.duration ≤ σ`
- `h₂ : A₂.mirror.duration ≤ σ`
- `j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay`
- `j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay`
- `k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ'`
- `k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ'`
- `hf : ∀ (i : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ D → ↑↑(f i) κ = 0`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a n) (b n)`
- `h' : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ' φ₁ φ₂ (a₂ n) (b₂ n)`
- `same : ∀ (n : ℕ), a n 0 = PhyslibColdAtoms.Scattering.extend (a₂ n 0)`
- `start : Filter.Tendsto (fun n => ‖a₂ n 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)‖) Filter.atTop (nhds 0)`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.exists_ladderFlight`

**Every start has a flight through the pulses on the whole ladders.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_ladderFlight.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) (t : ℝ) {σ ρ₀ ρ' : ℝ} (hσ : 0 ≤ σ)
  (hρ : ρ₀ ≤ ρ') (φ₁ φ₂ : ℝ)
  (x :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∃ a b, PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a b ∧ a 0 = x
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`

### `PhyslibColdAtoms.Scattering.LadderFlight.unique`

**It has only one.**

```lean
theorem PhyslibColdAtoms.Scattering.LadderFlight.unique.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂]
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {B X K : ℝ}
  (c₁ : A₁.Careful r₁ B X K) (c₂ : A₂.Careful r₂ B X K) {t σ ρ₀ ρ' φ₁ φ₂ : ℝ} (hσ : 0 ≤ σ)
  {a b a' b' :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (h : PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a b)
  (h' : PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a' b')
  (h0 : a 0 = a' 0) : (∀ s ∈ Set.Icc 0 σ, a s = a' s) ∧ ∀ s ∈ Set.Icc ρ₀ ρ', b s = b' s
```

Hypotheses:

- `c₁ : A₁.Careful r₁ B X K`
- `c₂ : A₂.Careful r₂ B X K`
- `hσ : 0 ≤ σ`
- `h : PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a b`
- `h' : PhyslibColdAtoms.Scattering.LadderFlight A₁ A₂ r₁ r₂ t σ ρ₀ ρ' φ₁ φ₂ a' b'`
- `h0 : a 0 = a' 0`
