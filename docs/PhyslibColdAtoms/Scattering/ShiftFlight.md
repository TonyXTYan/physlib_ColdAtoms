# A pair of atoms whose energies are shifted on the way

Module `PhyslibColdAtoms.Scattering.ShiftFlight`, source [`PhyslibColdAtoms/Scattering/ShiftFlight.lean`](../../../PhyslibColdAtoms/Scattering/ShiftFlight.lean).

## Overview

The two atoms of a pair fly through the quantum field, and each only gets a phase, as in `FieldShift`. This file follows the wave of the pair.

## Key results

* `withPhases` : a wave with the phases of the shifts. `pairShift` : the shifts of a pair are the sums of those of its atoms.
* `ShiftedWay.pair` : two atoms that only get phases on the way.
* `way_shift_le` : **the state of a pair after the way**, for a start near the two ideal momenta.

## Hypotheses

Those of `FieldShift` for each atom. Each atom has its own modes, and there is no force between the atoms on the way.

## A. The phases that a shift gives

### `PhyslibColdAtoms.Scattering.withPhases`

**The phases that the shifts `P` give in the time `T`.**

```lean
def PhyslibColdAtoms.Scattering.withPhases.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] (T : ℝ) (P : ι → S → ℝ) (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) (i : ι) :
  ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def withPhases (T : ℝ) (P : ι → S → ℝ) (x : ι → Packet S) (i : ι) : Packet S := mult (fun κ => ph (-(T * P i κ))) (x i)
```

### `PhyslibColdAtoms.Scattering.withPhases_sub`

```lean
theorem PhyslibColdAtoms.Scattering.withPhases_sub.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {T : ℝ} {P : ι → S → ℝ} (x y : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.withPhases T P (x - y) =
    PhyslibColdAtoms.Scattering.withPhases T P x - PhyslibColdAtoms.Scattering.withPhases T P y
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.norm_withPhases`

```lean
theorem PhyslibColdAtoms.Scattering.norm_withPhases.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {T : ℝ} {P : ι → S → ℝ} (mP : ∀ (i : ι), Measurable (P i))
  (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) (i : ι) :
  ‖PhyslibColdAtoms.Scattering.withPhases T P x i‖ = ‖x i‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mP : ∀ (i : ι), Measurable (P i)`

### `PhyslibColdAtoms.Scattering.sizeOf₂_withPhases`

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_withPhases.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {T : ℝ} {P : ι → S → ℝ} [Fintype ι] (mP : ∀ (i : ι), Measurable (P i))
  (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (PhyslibColdAtoms.Scattering.withPhases T P x) =
    PhyslibColdAtoms.Scattering.sizeOf₂ x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mP : ∀ (i : ι), Measurable (P i)`

### `PhyslibColdAtoms.Scattering.mult_ph_comm`

Two phases in turn.

```lean
theorem PhyslibColdAtoms.Scattering.mult_ph_comm.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {θ : S → ℝ}
  (mθ : Measurable θ) {m : S → ℂ} (hm : PhyslibColdAtoms.Scattering.Tame m)
  (f : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ κ))
      ((PhyslibColdAtoms.Scattering.mult m) f) =
    (PhyslibColdAtoms.Scattering.mult m)
      ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ κ)) f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mθ : Measurable θ`
- `hm : PhyslibColdAtoms.Scattering.Tame m`

### `PhyslibColdAtoms.Scattering.turned_diagonal`

```lean
theorem PhyslibColdAtoms.Scattering.turned_diagonal.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {T : ℝ} {P : ι → S → ℝ} [Fintype ι] [DecidableEq ι]
  (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.turned
      (fun κ => Matrix.diagonal fun i => PhyslibQuantumMechanics.Bragg.ph (-(T * P i κ))) x =
    PhyslibColdAtoms.Scattering.withPhases T P x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.withPhases_off`

```lean
theorem PhyslibColdAtoms.Scattering.withPhases_off.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S]
  [BorelSpace S] {T : ℝ} {P : ι → S → ℝ} {D : Set S} (mP : ∀ (i : ι), Measurable (P i))
  {x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h : ∀ (i : ι), ∀ᵐ (κ : S), κ ∉ D → ↑↑(x i) κ = 0) (i : ι) :
  ∀ᵐ (κ : S), κ ∉ D → ↑↑(PhyslibColdAtoms.Scattering.withPhases T P x i) κ = 0
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mP : ∀ (i : ι), Measurable (P i)`
- `h : ∀ (i : ι), ∀ᵐ (κ : S), κ ∉ D → ↑↑(x i) κ = 0`

### `PhyslibColdAtoms.Scattering.Steady.phase`

A slowly changing phase.

```lean
theorem PhyslibColdAtoms.Scattering.Steady.phase.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {t lam ℓ : ℝ}
  (ht : 0 < t) (ℓ0 : 0 ≤ ℓ) {f : ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (h : PhyslibColdAtoms.Scattering.Steady t lam f) {θ : S → ℝ} (mθ : Measurable θ)
  (hθ : ∀ (κ κ' : S), |θ κ - θ κ'| ≤ ℓ * ‖κ - κ'‖) :
  PhyslibColdAtoms.Scattering.Steady t (lam + ℓ * ‖f‖ / t)
    ((PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-θ κ)) f)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `ht : 0 < t`
- `ℓ0 : 0 ≤ ℓ`
- `h : PhyslibColdAtoms.Scattering.Steady t lam f`
- `mθ : Measurable θ`
- `hθ : ∀ (κ κ' : S), |θ κ - θ κ'| ≤ ℓ * ‖κ - κ'‖`

## B. The way of a pair

### `PhyslibColdAtoms.Scattering.pairShift`

**The shifts of a pair** are the sums of those of its atoms.

```lean
def PhyslibColdAtoms.Scattering.pairShift (s₁ s₂ : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ)
  (i : Fin 2 × Fin 2)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ℝ
```

Definition:

```lean
def pairShift (s₁ s₂ : Fin 2 → Space3 → ℝ) (i : Fin 2 × Fin 2) (κ : Both Space3 Space3) : ℝ := s₁ i.1 κ.fst + s₂ i.2 κ.snd
```

### `PhyslibColdAtoms.Scattering.SmallShift.nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.SmallShift.nonneg {l : ℝ}
  {s : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (h : PhyslibColdAtoms.Scattering.SmallShift s l) : 0 ≤ l
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.SmallShift s l`

### `PhyslibColdAtoms.Scattering.SmallShift.pair_size`

```lean
theorem PhyslibColdAtoms.Scattering.SmallShift.pair_size
  {s₁ s₂ : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ} {l : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l)
  (h₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l) (i : Fin 2 × Fin 2)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  |PhyslibColdAtoms.Scattering.pairShift s₁ s₂ i κ| ≤ 2 * l
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l`
- `h₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l`

### `PhyslibColdAtoms.Scattering.SmallShift.pair_slope`

```lean
theorem PhyslibColdAtoms.Scattering.SmallShift.pair_slope
  {s₁ s₂ : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ} {l : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l)
  (h₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l) (i : Fin 2 × Fin 2)
  (κ κ' :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  |PhyslibColdAtoms.Scattering.pairShift s₁ s₂ i κ -
        PhyslibColdAtoms.Scattering.pairShift s₁ s₂ i κ'| ≤
    2 * l * ‖κ - κ'‖
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l`
- `h₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l`

### `PhyslibColdAtoms.Scattering.SmallShift.pair_measurable`

```lean
theorem PhyslibColdAtoms.Scattering.SmallShift.pair_measurable
  {s₁ s₂ : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ} {l : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l)
  (h₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l) (i : Fin 2 × Fin 2) :
  Measurable (PhyslibColdAtoms.Scattering.pairShift s₁ s₂ i)
```

Hypotheses:

- `h₁ : PhyslibColdAtoms.Scattering.SmallShift s₁ l`
- `h₂ : PhyslibColdAtoms.Scattering.SmallShift s₂ l`

### `PhyslibColdAtoms.Scattering.ShiftedWay.pair`

**Two atoms that only get phases on the way.**

```lean
theorem PhyslibColdAtoms.Scattering.ShiftedWay.pair {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂]
  {F₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {F₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  {t₀ t₁ : ℝ} (hs : t₀ ≤ t₁) {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  {s₁ s₂ : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ} {z₁ z₂ : ℝ}
  (h₁ : PhyslibColdAtoms.Scattering.ShiftedWay F₁ D₁ t₀ t₁ s₁ z₁)
  (h₂ : PhyslibColdAtoms.Scattering.ShiftedWay F₂ D₂ t₀ t₁ s₂ z₂) (H₂ : F₂.Hermitian)
  (d₁ : ∀ (i : Fin 2 ⊕ ρ₁) (s : ℝ), F₁.strength i i s = 0)
  (d₂ : ∀ (i : Fin 2 ⊕ ρ₂) (s : ℝ), F₂.strength i i s = 0) (a : Fin 2 × Fin 2) :
  ∃ W,
    (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Turns (fun x => WithLp.toLp 2 (0, 0)) t₀ t₁ W ∧
      (∀
          (κ :
            PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3),
          W t₀ κ = 1) ∧
        ∀ κ ∈ {κ | WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂},
          ‖WithLp.toLp 2 fun j =>
                W t₁ κ j (PhyslibColdAtoms.Scattering.rung₂ a) -
                  1 *
                    PhyslibColdAtoms.Scattering.liftRung
                      (Matrix.diagonal fun i =>
                        PhyslibQuantumMechanics.Bragg.ph
                          (-((t₁ - t₀) * PhyslibColdAtoms.Scattering.pairShift s₁ s₂ i κ)))
                      a j‖ ≤
            z₁ + z₂
```

Hypotheses:

- `hs : t₀ ≤ t₁`
- `h₁ : PhyslibColdAtoms.Scattering.ShiftedWay F₁ D₁ t₀ t₁ s₁ z₁`
- `h₂ : PhyslibColdAtoms.Scattering.ShiftedWay F₂ D₂ t₀ t₁ s₂ z₂`
- `H₂ : F₂.Hermitian`
- `d₁ : ∀ (i : Fin 2 ⊕ ρ₁) (s : ℝ), F₁.strength i i s = 0`
- `d₂ : ∀ (i : Fin 2 ⊕ ρ₂) (s : ℝ), F₂.strength i i s = 0`

### `PhyslibColdAtoms.Scattering.linear_split`

How a linear map takes a difference apart.

```lean
theorem PhyslibColdAtoms.Scattering.linear_split.{u_1, u_2} {V : Type u_1} {V' : Type u_2} [AddCommGroup V]
  [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (f : V → V')
  (add : ∀ (x y : V), f (x + y) = f x + f y) (smul : ∀ (c : ℂ) (x : V), f (c • x) = c • f x) (γ : ℂ)
  (x a b : V) (p e : V') : f x - γ • p = f (x - γ • (a + b)) + γ • (f a + (f b - e + -1 • (p - e)))
```

Hypotheses:

- `add : ∀ (x y : V), f (x + y) = f x + f y`
- `smul : ∀ (c : ℂ) (x : V), f (c • x) = c • f x`

### `PhyslibColdAtoms.Scattering.way_split`

The state after the way, in parts that are small.

```lean
theorem PhyslibColdAtoms.Scattering.way_split {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] {T : ℝ}
  (W :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3 →
      Matrix ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) ℂ)
  (P :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℝ)
  (c :
    (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (x₀ y₀ :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  (γ₀ : ℂ) :
  PhyslibColdAtoms.Scattering.turned W c -
      γ₀ • PhyslibColdAtoms.Scattering.extend (PhyslibColdAtoms.Scattering.withPhases T P x₀) =
    PhyslibColdAtoms.Scattering.turned W (c - γ₀ • PhyslibColdAtoms.Scattering.extend x₀) +
      γ₀ •
        (PhyslibColdAtoms.Scattering.turned W (PhyslibColdAtoms.Scattering.extend (x₀ - y₀)) +
          (PhyslibColdAtoms.Scattering.turned W (PhyslibColdAtoms.Scattering.extend y₀) -
              PhyslibColdAtoms.Scattering.extend (PhyslibColdAtoms.Scattering.withPhases T P y₀) +
            -1 •
              PhyslibColdAtoms.Scattering.extend
                (PhyslibColdAtoms.Scattering.withPhases T P (x₀ - y₀))))
```

### `PhyslibColdAtoms.Scattering.exists_way_turn`

What the way does to a pair is one linear map, which makes no wave larger. To a wave `y₀` in the window it only gives the phases of the shifts.

```lean
theorem PhyslibColdAtoms.Scattering.exists_way_turn {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂]
  {F₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {F₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  {A B : ℝ} (S : (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Sound A B) (e₁ : F₁.Everywhere)
  (e₂ : F₂.Everywhere) (H₂ : F₂.Hermitian) (d₁ : ∀ (i : Fin 2 ⊕ ρ₁) (s : ℝ), F₁.strength i i s = 0)
  (d₂ : ∀ (i : Fin 2 ⊕ ρ₂) (s : ℝ), F₂.strength i i s = 0) {T t₀ t₁ : ℝ} (hs : t₀ ≤ t₁)
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  {s₁ s₂ : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (mP : ∀ (i : Fin 2 × Fin 2), Measurable (PhyslibColdAtoms.Scattering.pairShift s₁ s₂ i))
  {z₁ z₂ : ℝ} (z0 : 0 ≤ z₁ + z₂) (h₁ : PhyslibColdAtoms.Scattering.ShiftedWay F₁ D₁ t₀ t₁ s₁ z₁)
  (h₂ : PhyslibColdAtoms.Scattering.ShiftedWay F₂ D₂ t₀ t₁ s₂ z₂) :
  ∃ W,
    (∀
        (c :
          ℝ →
            (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
              ↥(PhyslibColdAtoms.Scattering.Packet
                  (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                    PhyslibColdAtoms.Scattering.Space3))),
        (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Moves T t₀ t₁ c →
          c t₁ = PhyslibColdAtoms.Scattering.turned W (c t₀)) ∧
      (∀
          (x :
            (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
              ↥(PhyslibColdAtoms.Scattering.Packet
                  (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                    PhyslibColdAtoms.Scattering.Space3))),
          PhyslibColdAtoms.Scattering.sizeOf₂ (PhyslibColdAtoms.Scattering.turned W x) ≤
            PhyslibColdAtoms.Scattering.sizeOf₂ x) ∧
        ∀
          {y₀ :
            Fin 2 × Fin 2 →
              ↥(PhyslibColdAtoms.Scattering.Packet
                  (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                    PhyslibColdAtoms.Scattering.Space3))},
          (∀ (a : Fin 2 × Fin 2),
              ∀ᵐ (κ :
                PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                  PhyslibColdAtoms.Scattering.Space3),
                κ ∉ {κ | WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂} → ↑↑(y₀ a) κ = 0) →
            PhyslibColdAtoms.Scattering.sizeOf₂
                (PhyslibColdAtoms.Scattering.turned W (PhyslibColdAtoms.Scattering.extend y₀) -
                  PhyslibColdAtoms.Scattering.extend
                    (PhyslibColdAtoms.Scattering.withPhases (t₁ - t₀)
                      (PhyslibColdAtoms.Scattering.pairShift s₁ s₂) y₀)) ≤
              (z₁ + z₂) * ∑ a, ‖y₀ a‖
```

Hypotheses:

- `S : (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Sound A B`
- `e₁ : F₁.Everywhere`
- `e₂ : F₂.Everywhere`
- `H₂ : F₂.Hermitian`
- `d₁ : ∀ (i : Fin 2 ⊕ ρ₁) (s : ℝ), F₁.strength i i s = 0`
- `d₂ : ∀ (i : Fin 2 ⊕ ρ₂) (s : ℝ), F₂.strength i i s = 0`
- `hs : t₀ ≤ t₁`
- `mP : ∀ (i : Fin 2 × Fin 2), Measurable (PhyslibColdAtoms.Scattering.pairShift s₁ s₂ i)`
- `z0 : 0 ≤ z₁ + z₂`
- `h₁ : PhyslibColdAtoms.Scattering.ShiftedWay F₁ D₁ t₀ t₁ s₁ z₁`
- `h₂ : PhyslibColdAtoms.Scattering.ShiftedWay F₂ D₂ t₀ t₁ s₂ z₂`

### `PhyslibColdAtoms.Scattering.way_shift_le`

**The state of a pair after the way**, for a start that is near a state `x₀` of the ideal pulses. The state `y₀` is close to `x₀` and has its momenta in the window.

```lean
theorem PhyslibColdAtoms.Scattering.way_shift_le {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂]
  {F₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) PhyslibColdAtoms.Scattering.Space3}
  {F₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) PhyslibColdAtoms.Scattering.Space3}
  {A B : ℝ} (S : (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Sound A B) (e₁ : F₁.Everywhere)
  (e₂ : F₂.Everywhere) (H₂ : F₂.Hermitian) (d₁ : ∀ (i : Fin 2 ⊕ ρ₁) (s : ℝ), F₁.strength i i s = 0)
  (d₂ : ∀ (i : Fin 2 ⊕ ρ₂) (s : ℝ), F₂.strength i i s = 0) {T t₀ t₁ : ℝ} (hs : t₀ ≤ t₁)
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  {s₁ s₂ : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (mP : ∀ (i : Fin 2 × Fin 2), Measurable (PhyslibColdAtoms.Scattering.pairShift s₁ s₂ i))
  {z₁ z₂ : ℝ} (z0 : 0 ≤ z₁ + z₂) (h₁ : PhyslibColdAtoms.Scattering.ShiftedWay F₁ D₁ t₀ t₁ s₁ z₁)
  (h₂ : PhyslibColdAtoms.Scattering.ShiftedWay F₂ D₂ t₀ t₁ s₂ z₂)
  {c :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))}
  (hc : (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Moves T t₀ t₁ c)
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
        κ ∉ {κ | WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂} → ↑↑(y₀ a) κ = 0)
  {γ₀ : ℂ} (g₀ : ‖γ₀‖ = 1) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (c t₁ -
        γ₀ •
          PhyslibColdAtoms.Scattering.extend
            (PhyslibColdAtoms.Scattering.withPhases (t₁ - t₀)
              (PhyslibColdAtoms.Scattering.pairShift s₁ s₂) x₀)) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (c t₀ - γ₀ • PhyslibColdAtoms.Scattering.extend x₀) +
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
- `hs : t₀ ≤ t₁`
- `mP : ∀ (i : Fin 2 × Fin 2), Measurable (PhyslibColdAtoms.Scattering.pairShift s₁ s₂ i)`
- `z0 : 0 ≤ z₁ + z₂`
- `h₁ : PhyslibColdAtoms.Scattering.ShiftedWay F₁ D₁ t₀ t₁ s₁ z₁`
- `h₂ : PhyslibColdAtoms.Scattering.ShiftedWay F₂ D₂ t₀ t₁ s₂ z₂`
- `hc : (PhyslibColdAtoms.Scattering.pairLasers F₁ F₂).Moves T t₀ t₁ c`
- `hy : ∀ (a : Fin 2 × Fin 2), ∀ᵐ (κ : PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3 PhyslibColdAtoms.Scattering.Space3), κ ∉ {κ | WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂} → ↑↑(y₀ a) κ = 0`
- `g₀ : ‖γ₀‖ = 1`
