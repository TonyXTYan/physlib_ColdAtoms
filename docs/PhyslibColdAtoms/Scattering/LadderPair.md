# Two atoms on their ladders during one pulse

Module `PhyslibColdAtoms.Scattering.LadderPair`, source [`PhyslibColdAtoms/Scattering/LadderPair.lean`](../../../PhyslibColdAtoms/Scattering/LadderPair.lean).

## Overview

The two states of each atom, and what the lasers send to the other rungs, are known exactly for quiet lasers (`LadderBeam`). The real lasers also act on the atoms that went astray. This file bounds
the difference. Only the few stray atoms feel it, and real lasers keep the number of atoms, so it is of the order of the area of the pulse times the stray amplitude.

## Key results

* `sizeOf₂_sub_le` : how far two solutions with different strengths move apart.
* `ladder_pulse_le` : **what the wrong rungs cost a pair in one pulse**, for any number of rungs.

## Hypotheses

No force between the atoms during the pulses.

## A. Real lasers and quiet ones

### `PhyslibColdAtoms.Scattering.sum_push_sub_le`

How differently two lasers push the same atom.

```lean
theorem PhyslibColdAtoms.Scattering.sum_push_sub_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L L' : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B)
  (e1 : L'.energy = L.energy) (e2 : L'.profile = L.profile) (T s : ℝ)
  (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  ∑ i, ‖L.push T s x i - L'.push T s x i‖ ≤
    B * ∑ j, (∑ i, ‖L.strength i j s - L'.strength i j s‖) * ‖x j‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `e1 : L'.energy = L.energy`
- `e2 : L'.profile = L.profile`

### `PhyslibColdAtoms.Scattering.sizeOf₂_sub_le`

**How far the atoms of real lasers get away from those of quiet ones** in one pulse.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_sub_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L L' : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B)
  (hH : L.Hermitian) (e1 : L'.energy = L.energy) (e2 : L'.profile = L.profile) {T s₀ s₁ : ℝ}
  (hs : s₀ ≤ s₁) {a a' : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} (ha : L.Moves T s₀ s₁ a)
  (ha' : L'.Moves T s₀ s₁ a') {H H' : ℝ → ℝ} (cH : ContinuousOn H (Set.Icc s₀ s₁))
  (dH : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt H (H' s) (Set.Ici s) s)
  (he :
    ∀ s ∈ Set.Ico s₀ s₁, B * ∑ j, (∑ i, ‖L.strength i j s - L'.strength i j s‖) * ‖a' s j‖ ≤ H' s) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (a s₁ - a' s₁) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (a s₀ - a' s₀) + (H s₁ - H s₀)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hH : L.Hermitian`
- `e1 : L'.energy = L.energy`
- `e2 : L'.profile = L.profile`
- `hs : s₀ ≤ s₁`
- `ha : L.Moves T s₀ s₁ a`
- `ha' : L'.Moves T s₀ s₁ a'`
- `cH : ContinuousOn H (Set.Icc s₀ s₁)`
- `dH : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt H (H' s) (Set.Ici s) s`
- `he : ∀ s ∈ Set.Ico s₀ s₁, B * ∑ j, (∑ i, ‖L.strength i j s - L'.strength i j s‖) * ‖a' s j‖ ≤ H' s`

### `PhyslibColdAtoms.Scattering.sizeOf₂_phase`

Free phases don't change the number of atoms.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_phase.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {θ : ι → S → ℝ} (mθ : ∀ (i : ι), Measurable (θ i))
  (x : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (PhyslibColdAtoms.Scattering.sizeOf₂ fun i =>
      (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (θ i κ)) (x i)) =
    PhyslibColdAtoms.Scattering.sizeOf₂ x
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `mθ : ∀ (i : ι), Measurable (θ i)`

### `PhyslibColdAtoms.Scattering.hasDerivWithinAt_pulseTime`

The time in a pulse goes on only during the pulse.

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivWithinAt_pulseTime
  (P : PhyslibQuantumMechanics.Bragg.PulseShape) (s₀ s : ℝ) :
  HasDerivWithinAt (PhyslibColdAtoms.Scattering.pulseTime P s₀)
    (if s ∈ Set.Ico s₀ (s₀ + P.duration) then 1 else 0) (Set.Ici s) s
```

## B. Steps on a ladder

### `PhyslibColdAtoms.Scattering.astray`

One for the wrong states.

```lean
def PhyslibColdAtoms.Scattering.astray.{u_1} {ρ : Type u_1} : Fin 2 ⊕ ρ → ℝ
```

Definition:

```lean
def astray : Fin 2 ⊕ ρ → ℝ := Sum.elim 0 1
```

### `PhyslibColdAtoms.Scattering.astray_mem`

```lean
theorem PhyslibColdAtoms.Scattering.astray_mem.{u_1} {ρ : Type u_1} (j : Fin 2 ⊕ ρ) :
  0 ≤ PhyslibColdAtoms.Scattering.astray j ∧ PhyslibColdAtoms.Scattering.astray j ≤ 1
```

### `PhyslibColdAtoms.Scattering.nextTo`

One for the two states next to the right ones.

```lean
def PhyslibColdAtoms.Scattering.nextTo.{u_1} {ρ : Type u_1} (rung : ρ → ℤ) (q : ρ) : ℝ
```

Definition:

```lean
def nextTo (rung : ρ → ℤ) (q : ρ) : ℝ := (if rung q = 2 then 1 else 0) + if rung q = -1 then 1 else 0
```

### `PhyslibColdAtoms.Scattering.nextTo_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.nextTo_nonneg.{u_1} {ρ : Type u_1} (rung : ρ → ℤ) (q : ρ) :
  0 ≤ PhyslibColdAtoms.Scattering.nextTo rung q
```

### `PhyslibColdAtoms.Scattering.sum_ite_rung_le`

```lean
theorem PhyslibColdAtoms.Scattering.sum_ite_rung_le.{u_2} {ι : Type u_2} [Fintype ι] {r : ι → ℤ}
  (hr : Function.Injective r) (n : ℤ) : (∑ i, if r i = n then 1 else 0) ≤ 1
```

Hypotheses:

- `hr : Function.Injective r`

### `PhyslibColdAtoms.Scattering.sum_nextTo_le`

```lean
theorem PhyslibColdAtoms.Scattering.sum_nextTo_le.{u_1} {ρ : Type u_1} [Fintype ρ] {rung : ρ → ℤ}
  (hr : Function.Injective rung) : ∑ q, PhyslibColdAtoms.Scattering.nextTo rung q ≤ 2
```

Hypotheses:

- `hr : Function.Injective rung`

### `PhyslibColdAtoms.Scattering.rungs_injective`

```lean
theorem PhyslibColdAtoms.Scattering.rungs_injective.{u_1} {ρ : Type u_1} {rung : ρ → ℤ}
  (hr : Function.Injective rung) (h01 : ∀ (q : ρ), rung q ≠ 0 ∧ rung q ≠ 1) :
  Function.Injective (PhyslibColdAtoms.Scattering.rungs rung)
```

Hypotheses:

- `hr : Function.Injective rung`
- `h01 : ∀ (q : ρ), rung q ≠ 0 ∧ rung q ≠ 1`

### `PhyslibColdAtoms.Scattering.sum_norm_hop_le`

From each rung there are at most two steps.

```lean
theorem PhyslibColdAtoms.Scattering.sum_norm_hop_le.{u_2} {ι : Type u_2} [Fintype ι] {r : ι → ℤ}
  (hr : Function.Injective r) (φ : ℝ) (n : ℤ) : ∑ i, ‖PhyslibColdAtoms.Scattering.hop φ (r i) n‖ ≤ 2
```

Hypotheses:

- `hr : Function.Injective r`

## C. One pulse on two ladders

### `PhyslibColdAtoms.Scattering.pairLasers_hermitian`

```lean
theorem PhyslibColdAtoms.Scattering.pairLasers_hermitian.{u_1, u_2, u_3, u_4} {S₁ : Type u_1}
  {S₂ : Type u_2} {ι₁ : Type u_3} {ι₂ : Type u_4} [DecidableEq ι₁] [DecidableEq ι₂]
  {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂}
  (h₁ : L₁.Hermitian) (h₂ : L₂.Hermitian) : (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Hermitian
```

Hypotheses:

- `h₁ : L₁.Hermitian`
- `h₂ : L₂.Hermitian`

### `PhyslibColdAtoms.Scattering.sum_pair_strength_le`

The steps out of one state of the pair are those of its two atoms.

```lean
theorem PhyslibColdAtoms.Scattering.sum_pair_strength_le.{u_1, u_2, u_3, u_4} {S₁ : Type u_1}
  {S₂ : Type u_2} {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
  [DecidableEq ι₂] {L₁ L₁' : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {L₂ L₂' : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} (j : ι₁ × ι₂) (s : ℝ) :
  ∑ i,
      ‖(PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).strength i j s -
          (PhyslibColdAtoms.Scattering.pairLasers L₁' L₂').strength i j s‖ ≤
    ∑ i, ‖L₁.strength i j.1 s - L₁'.strength i j.1 s‖ +
      ∑ i, ‖L₂.strength i j.2 s - L₂'.strength i j.2 s‖
```

### `PhyslibColdAtoms.Scattering.sum_quiet_le`

What the quiet lasers leave out.

```lean
theorem PhyslibColdAtoms.Scattering.sum_quiet_le.{u_1, u_3} {S₁ : Type u_1} {ρ₁ : Type u_3} [Fintype ρ₁]
  {energy : Fin 2 ⊕ ρ₁ → S₁ → ℝ} {rung : ρ₁ → ℤ}
  (hr : Function.Injective (PhyslibColdAtoms.Scattering.rungs rung))
  {P : PhyslibQuantumMechanics.Bragg.PulseShape} {m m' : ℝ}
  (hP : PhyslibColdAtoms.Scattering.Gentle P m m') (s₀ : ℝ) (g : S₁ → ℝ) (φ : ℝ) (j : Fin 2 ⊕ ρ₁)
  (s : ℝ) :
  ∑ i,
      ‖(PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).strength i j s -
          (PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).quiet.strength i j s‖ ≤
    PhyslibColdAtoms.Scattering.astray j * (m * if s ∈ Set.Ico s₀ (s₀ + P.duration) then 1 else 0)
```

Hypotheses:

- `hr : Function.Injective (PhyslibColdAtoms.Scattering.rungs rung)`
- `hP : PhyslibColdAtoms.Scattering.Gentle P m m'`

### `PhyslibColdAtoms.Scattering.ladder_pulse_le`

**What the wrong states cost in one pulse.** `a` solves the equation of motion with the real lasers and `a'` with the quiet ones. The amplitudes of `a'` in the states `j` are at most
`N w₁(j₁) w₂(j₂)` in size, up to some small `θ`.

```lean
theorem PhyslibColdAtoms.Scattering.ladder_pulse_le.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁] [MeasurableSpace S₁]
  [BorelSpace S₁] [NormedAddCommGroup S₂] [InnerProductSpace ℝ S₂] [FiniteDimensional ℝ S₂]
  [MeasurableSpace S₂] [BorelSpace S₂] {ρ₁ : Type u_3} {ρ₂ : Type u_4} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {L₁ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₁) S₁}
  {L₂ : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ₂) S₂} (H₁ : L₁.Hermitian) (H₂ : L₂.Hermitian)
  {P₁ P₂ : PhyslibQuantumMechanics.Bragg.PulseShape} {m₁ m₂ r₁ r₂ : ℝ} (m10 : 0 ≤ m₁) (m20 : 0 ≤ m₂)
  (q₁ :
    ∀ (j : Fin 2 ⊕ ρ₁) (s : ℝ),
      ∑ i, ‖L₁.strength i j s - L₁.quiet.strength i j s‖ ≤
        PhyslibColdAtoms.Scattering.astray j *
          (m₁ * if s ∈ Set.Ico r₁ (r₁ + P₁.duration) then 1 else 0))
  (q₂ :
    ∀ (j : Fin 2 ⊕ ρ₂) (s : ℝ),
      ∑ i, ‖L₂.strength i j s - L₂.quiet.strength i j s‖ ≤
        PhyslibColdAtoms.Scattering.astray j *
          (m₂ * if s ∈ Set.Ico r₂ (r₂ + P₂.duration) then 1 else 0))
  {A B : ℝ} (B0 : 0 ≤ B) (hL : (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Regular A B)
  {T s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
  {a a' :
    ℝ →
      (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂) →
        ↥(PhyslibColdAtoms.Scattering.Packet (PhyslibColdAtoms.Scattering.Both S₁ S₂))}
  (ha : (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Moves T s₀ s₁ a)
  (ha' : (PhyslibColdAtoms.Scattering.pairLasers L₁.quiet L₂.quiet).Moves T s₀ s₁ a')
  {w₁ : Fin 2 ⊕ ρ₁ → ℝ} {w₂ : Fin 2 ⊕ ρ₂ → ℝ} {N θ α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hN : 0 ≤ N)
  (b1 : ∑ j, PhyslibColdAtoms.Scattering.astray j * w₁ j ≤ α)
  (b2 : ∑ j, PhyslibColdAtoms.Scattering.astray j * w₂ j ≤ α) (b3 : ∑ j, w₁ j ≤ β)
  (b4 : ∑ j, w₂ j ≤ β) (w20 : ∀ (j : Fin 2 ⊕ ρ₂), 0 ≤ w₂ j)
  (hw :
    ∀ s ∈ Set.Icc s₀ s₁, ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ‖a' s j‖ ≤ N * (w₁ j.1 * w₂ j.2) + θ)
  (θ0 : 0 ≤ θ) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (a s₁ - a' s₁) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (a s₀ - a' s₀) +
      B * (m₁ * P₁.duration + m₂ * P₂.duration) *
        (N * (α * β) + ↑(Fintype.card ((Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂))) * θ)
```

Hypotheses:

- `[FiniteDimensional ℝ S₁]`
- `[BorelSpace S₁]`
- `[FiniteDimensional ℝ S₂]`
- `[BorelSpace S₂]`
- `H₁ : L₁.Hermitian`
- `H₂ : L₂.Hermitian`
- `m10 : 0 ≤ m₁`
- `m20 : 0 ≤ m₂`
- `q₁ : ∀ (j : Fin 2 ⊕ ρ₁) (s : ℝ), ∑ i, ‖L₁.strength i j s - L₁.quiet.strength i j s‖ ≤ PhyslibColdAtoms.Scattering.astray j * (m₁ * if s ∈ Set.Ico r₁ (r₁ + P₁.duration) then 1 else 0)`
- `q₂ : ∀ (j : Fin 2 ⊕ ρ₂) (s : ℝ), ∑ i, ‖L₂.strength i j s - L₂.quiet.strength i j s‖ ≤ PhyslibColdAtoms.Scattering.astray j * (m₂ * if s ∈ Set.Ico r₂ (r₂ + P₂.duration) then 1 else 0)`
- `B0 : 0 ≤ B`
- `hL : (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Regular A B`
- `hs : s₀ ≤ s₁`
- `ha : (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Moves T s₀ s₁ a`
- `ha' : (PhyslibColdAtoms.Scattering.pairLasers L₁.quiet L₂.quiet).Moves T s₀ s₁ a'`
- `hα : 0 ≤ α`
- `hβ : 0 ≤ β`
- `hN : 0 ≤ N`
- `b1 : ∑ j, PhyslibColdAtoms.Scattering.astray j * w₁ j ≤ α`
- `b2 : ∑ j, PhyslibColdAtoms.Scattering.astray j * w₂ j ≤ α`
- `b3 : ∑ j, w₁ j ≤ β`
- `b4 : ∑ j, w₂ j ≤ β`
- `w20 : ∀ (j : Fin 2 ⊕ ρ₂), 0 ≤ w₂ j`
- `hw : ∀ s ∈ Set.Icc s₀ s₁, ∀ (j : (Fin 2 ⊕ ρ₁) × (Fin 2 ⊕ ρ₂)), ‖a' s j‖ ≤ N * (w₁ j.1 * w₂ j.2) + θ`
- `θ0 : 0 ≤ θ`
