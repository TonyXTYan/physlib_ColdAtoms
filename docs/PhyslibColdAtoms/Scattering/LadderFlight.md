# The flight of a pair through two pulses on the ladders

Module `PhyslibColdAtoms.Scattering.LadderFlight`, source [`PhyslibColdAtoms/Scattering/LadderFlight.lean`](../../../PhyslibColdAtoms/Scattering/LadderFlight.lean).

## Overview

The equation of motion of the two atoms of a pair, when each pulse reaches all rungs, and how the two states of each atom sit among the others.

## Key results

* `LadderFlight` : **the equation of motion of a pair on the ladders**, from the start of the mirror pulses to the end of the splitting pulses.
* `quiet_restrict` : with quiet lasers the two states obey the equation of motion of the two states alone.

## Hypotheses

Those of `PairFlight` in `AtomPlaces`, with any finite set of further rungs for each atom in place of two states only.

## A. The two states among the others

### `PhyslibColdAtoms.Scattering.extend`

The amplitudes of a pair in the two states of each atom, and zero in all others.

```lean
def PhyslibColdAtoms.Scattering.extend.{u_1, u_2, u_3} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ρ₁ : Type u_2}
  {ρ₂ : Type u_3} (f : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S))
  (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def extend (f : Fin 2 × Fin 2 → Packet S) (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) : Packet S := j.1.elim (fun a => j.2.elim (fun b => f (a, b)) 0) 0
```

### `PhyslibColdAtoms.Scattering.rung₂`

The states of a pair as rungs.

```lean
def PhyslibColdAtoms.Scattering.rung₂.{u_2, u_3} {ρ₁ : Type u_2} {ρ₂ : Type u_3} (i : Fin 2 × Fin 2) :
  (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)
```

Definition:

```lean
def rung₂ (i : Fin 2 × Fin 2) : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) := (.inl i.1, .inl i.2)
```

### `PhyslibColdAtoms.Scattering.extend_cases`

```lean
theorem PhyslibColdAtoms.Scattering.extend_cases.{u_1, u_2, u_3} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ρ₁ : Type u_2}
  {ρ₂ : Type u_3} (f : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S))
  (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)) :
  (∃ i, j = PhyslibColdAtoms.Scattering.rung₂ i ∧ PhyslibColdAtoms.Scattering.extend f j = f i) ∨
    (∀ (i : Fin 2 × Fin 2), j ≠ PhyslibColdAtoms.Scattering.rung₂ i) ∧
      PhyslibColdAtoms.Scattering.extend f j = 0
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.sum_norm_extend_le`

The sizes of four amplitudes add up to at most twice their size in the mean square.

```lean
theorem PhyslibColdAtoms.Scattering.sum_norm_extend_le.{u_1, u_2, u_3} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ρ₁ : Type u_2}
  {ρ₂ : Type u_3} [Fintype ρ₁] [Fintype ρ₂]
  (f : Fin 2 × Fin 2 → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ∑ j, ‖PhyslibColdAtoms.Scattering.extend f j‖ ≤ 2 * PhyslibColdAtoms.Scattering.sizeOf₂ f
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.weighed`

The amplitudes with a weight for each state.

```lean
def PhyslibColdAtoms.Scattering.weighed.{u_1, u_4} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_4}
  (χ : ι → ℝ) (a : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) (j : ι) :
  ↥(PhyslibColdAtoms.Scattering.Packet S)
```

Definition:

```lean
noncomputable def weighed {ι : Type*} (χ : ι → ℝ) (a : ι → Packet S) (j : ι) : Packet S := ((χ j : ℝ) : ℂ) • a j
```

### `PhyslibColdAtoms.Scattering.sizeOf₂_mult_le`

**One packet sent into several states**, by functions of the momentum. The size in the mean square is at most that of the functions, wherever there are atoms.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_mult_le.{u_1, u_4} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_4}
  [Fintype ι] {χ : ι → ℝ} {m : ι → S → ℂ} (hm : ∀ (j : ι), PhyslibColdAtoms.Scattering.Tame (m j))
  {D : Set S} {C : ℝ} (C0 : 0 ≤ C) (hC : ∀ κ ∈ D, ∑ j, χ j ^ 2 * ‖m j κ‖ ^ 2 ≤ C ^ 2)
  {f : ↥(PhyslibColdAtoms.Scattering.Packet S)} (hf : ∀ᵐ (κ : S), κ ∉ D → ↑↑f κ = 0) :
  PhyslibColdAtoms.Scattering.sizeOf₂
      (PhyslibColdAtoms.Scattering.weighed χ fun j => (PhyslibColdAtoms.Scattering.mult (m j)) f) ≤
    C * ‖f‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hm : ∀ (j : ι), PhyslibColdAtoms.Scattering.Tame (m j)`
- `C0 : 0 ≤ C`
- `hC : ∀ κ ∈ D, ∑ j, χ j ^ 2 * ‖m j κ‖ ^ 2 ≤ C ^ 2`
- `hf : ∀ᵐ (κ : S), κ ∉ D → ↑↑f κ = 0`

## B. The flight

### `PhyslibColdAtoms.Scattering.LadderFlight`

**The two atoms of a pair fly through their pulses, and each pulse reaches all rungs of their ladders.** As in `PairFlight`, `a` are the amplitudes during the mirror pulses and `b` those during the
splitting pulses.

```lean
structure PhyslibColdAtoms.Scattering.LadderFlight.{u_1, u_2} {ρ₁ : Type u_1} {ρ₂ : Type u_2} [Fintype ρ₁]
  [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (r₁ : ρ₁ → ℤ) (r₂ : ρ₂ → ℤ) (t σ ρ₀ ρ₁' φ₁ φ₂ : ℝ)
  (a b :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))) :
  Prop
```

Definition:

```lean
structure LadderFlight (t σ ρ₀ ρ₁' φ₁ φ₂ : ℝ) (a b : ℝ → (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) → Packet (Both Space3 Space3)) : Prop where
  mirror : (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).Moves t 0 σ a
  split : (pairLasers (A₁.splitLadder r₁ φ₁) (A₂.splitLadder r₂ φ₂)).Moves (2 * t) ρ₀ ρ₁' b
  flight : ∀ n, b ρ₀ n = mult (fun κ => ph (-(t * (pairLasers (A₁.mirrorLadder r₁) (A₂.mirrorLadder r₂)).energy n κ))) (a σ n)
```

### `PhyslibColdAtoms.Scattering.quiet_restrict`

The two states of quiet lasers obey the equation of motion of the two states alone.

```lean
theorem PhyslibColdAtoms.Scattering.quiet_restrict.{u_1, u_2, u_3, u_4} {ρ₁ : Type u_1} {ρ₂ : Type u_2}
  [Fintype ρ₁] [Fintype ρ₂] [DecidableEq ρ₁] [DecidableEq ρ₂] {S₁ : Type u_3} {S₂ : Type u_4}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {L₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) S₁}
  {L₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) S₂} {T s₀ s₁ : ℝ}
  {a :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))}
  (h : (PhyslibColdAtoms.Scattering.pairLasers L₁.quiet L₂.quiet).Moves T s₀ s₁ a) :
  (PhyslibColdAtoms.Scattering.pairLasers L₁.two L₂.two).Moves T s₀ s₁ fun s i =>
    a s (PhyslibColdAtoms.Scattering.rung₂ i)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `h : (PhyslibColdAtoms.Scattering.pairLasers L₁.quiet L₂.quiet).Moves T s₀ s₁ a`
