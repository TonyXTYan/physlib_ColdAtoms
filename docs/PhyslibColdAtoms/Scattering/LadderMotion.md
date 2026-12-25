# Lasers keep the number of atoms, and a small push does little

Module `PhyslibColdAtoms.Scattering.LadderMotion`, source [`PhyslibColdAtoms/Scattering/LadderMotion.lean`](../../../PhyslibColdAtoms/Scattering/LadderMotion.lean).

## Overview

Real laser beams only move atoms from one momentum state to another. So two solutions of the equation of motion with nearly the same push stay close to each other, by the time integral of the
difference of the pushes, however many states there are. `LadderPair` uses this for the momentum states that a pulse shouldn't reach.

## Key results

* `Lasers.Hermitian` : the way from `i` to `j` is the way back run backwards.
* `re_inner_push` : such lasers make no atoms and lose none.
* `sizeOf₂_le` : **a small extra push moves few atoms**, for any number of states.
* `Lasers.Moves.sizeOf₂_le` : the number of atoms in all states together doesn't grow.

## Hypotheses

Those of `Lasers.Regular`, for finitely many states.

## A. Lasers that only move atoms

### `PhyslibColdAtoms.Scattering.sizeOf₂`

The square root of the number of atoms in all states together.

```lean
def PhyslibColdAtoms.Scattering.sizeOf₂.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (a : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) : ℝ
```

Definition:

```lean
noncomputable def sizeOf₂ (a : ι → Packet S) : ℝ := Real.sqrt (∑ i, ‖a i‖ ^ 2)
```

### `PhyslibColdAtoms.Scattering.Lasers.Hermitian`

**Real lasers**: the way from `i` to `j` is the way from `j` to `i` run backwards.

```lean
def PhyslibColdAtoms.Scattering.Lasers.Hermitian.{u_1, u_2} {S : Type u_1} {ι : Type u_2}
  (L : PhyslibColdAtoms.Scattering.Lasers ι S) : Prop
```

Definition:

```lean
def Lasers.Hermitian (L : Lasers ι S) : Prop := ∀ i j s v, conj (L.strength i j s * L.profile i j v) = L.strength j i s * L.profile j i v
```

### `PhyslibColdAtoms.Scattering.inner_term`

```lean
theorem PhyslibColdAtoms.Scattering.inner_term.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  (L : PhyslibColdAtoms.Scattering.Lasers ι S) {A B : ℝ} (hL : L.Regular A B) (i j : ι) (T s : ℝ)
  (f f' : ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  inner ℂ f
      (L.strength i j s •
        (PhyslibColdAtoms.Scattering.mult fun κ =>
            PhyslibQuantumMechanics.Bragg.ph (s * L.energy i κ))
          ((PhyslibColdAtoms.Scattering.atPlace (L.profile i j) T)
            ((PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph (-(s * L.energy j κ)))
              f'))) =
    ∫ (y : S),
      L.strength i j s * L.profile i j ((2 * Real.pi / T) • y) *
        ((starRingEnd ℂ)
            (↑↑(PhyslibColdAtoms.Scattering.inSpace
                    ((PhyslibColdAtoms.Scattering.mult fun κ =>
                        PhyslibQuantumMechanics.Bragg.ph (-(s * L.energy i κ)))
                      f))
              y) *
          ↑↑(PhyslibColdAtoms.Scattering.inSpace
                  ((PhyslibColdAtoms.Scattering.mult fun κ =>
                      PhyslibQuantumMechanics.Bragg.ph (-(s * L.energy j κ)))
                    f'))
            y)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`

### `PhyslibColdAtoms.Scattering.re_inner_push`

**Such lasers neither make nor destroy atoms.**

```lean
theorem PhyslibColdAtoms.Scattering.re_inner_push.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (L : PhyslibColdAtoms.Scattering.Lasers ι S) {A B : ℝ} (hL : L.Regular A B)
  (hH : L.Hermitian) (T s : ℝ) (a : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  (∑ i, inner ℂ (a i) (L.push T s a i)).re = 0
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hH : L.Hermitian`

## B. A second push

### `PhyslibColdAtoms.Scattering.sizeOf₂_le`

**How far a second push takes the atoms.** `d` solves the equation of motion with a further term `e`, which is at most `H'` in size, in the mean square. Then `d` grows by at most the change of `H`.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B)
  (hH : L.Hermitian) {T s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
  {d e : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)} (cd : ContinuousOn d (Set.Icc s₀ s₁))
  (dd : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt d (L.push T s (d s) + e s) (Set.Ici s) s)
  {H H' : ℝ → ℝ} (cH : ContinuousOn H (Set.Icc s₀ s₁))
  (dH : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt H (H' s) (Set.Ici s) s)
  (he : ∀ s ∈ Set.Ico s₀ s₁, PhyslibColdAtoms.Scattering.sizeOf₂ (e s) ≤ H' s) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (d s₁) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ (d s₀) + (H s₁ - H s₀)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hH : L.Hermitian`
- `hs : s₀ ≤ s₁`
- `cd : ContinuousOn d (Set.Icc s₀ s₁)`
- `dd : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt d (L.push T s (d s) + e s) (Set.Ici s) s`
- `cH : ContinuousOn H (Set.Icc s₀ s₁)`
- `dH : ∀ s ∈ Set.Ico s₀ s₁, HasDerivWithinAt H (H' s) (Set.Ici s) s`
- `he : ∀ s ∈ Set.Ico s₀ s₁, PhyslibColdAtoms.Scattering.sizeOf₂ (e s) ≤ H' s`

### `PhyslibColdAtoms.Scattering.sizeOf₂_le_sum`

The sum of the sizes is at least the size in the mean square.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_le_sum.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (a : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.sizeOf₂ a ≤ ∑ i, ‖a i‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.Lasers.Moves.sizeOf₂_le`

**The number of atoms in all states together doesn't grow.**

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Moves.sizeOf₂_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {A B : ℝ} (hL : L.Regular A B)
  (hH : L.Hermitian) {T s₀ s₁ : ℝ} {a : ℝ → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)}
  (ha : L.Moves T s₀ s₁ a) {s : ℝ} (hs : s ∈ Set.Icc s₀ s₁) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (a s) ≤ PhyslibColdAtoms.Scattering.sizeOf₂ (a s₀)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hH : L.Hermitian`
- `ha : L.Moves T s₀ s₁ a`
- `hs : s ∈ Set.Icc s₀ s₁`

### `PhyslibColdAtoms.Scattering.sizeOf₂_eq_norm`

The size in the mean square is a norm.

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_eq_norm.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (a : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.sizeOf₂ a = ‖WithLp.toLp 2 a‖
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.sizeOf₂_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_nonneg.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (a : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  0 ≤ PhyslibColdAtoms.Scattering.sizeOf₂ a
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.sizeOf₂_add_le`

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_add_le.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (a b : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (a + b) ≤
    PhyslibColdAtoms.Scattering.sizeOf₂ a + PhyslibColdAtoms.Scattering.sizeOf₂ b
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.sizeOf₂_sum_le`

```lean
theorem PhyslibColdAtoms.Scattering.sizeOf₂_sum_le.{u_1, u_2, u_3} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] {β : Type u_3} (u : Finset β) (a : β → ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) :
  PhyslibColdAtoms.Scattering.sizeOf₂ (∑ b ∈ u, a b) ≤
    ∑ b ∈ u, PhyslibColdAtoms.Scattering.sizeOf₂ (a b)
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`

### `PhyslibColdAtoms.Scattering.sqrt_sum_add_sq_le`

The triangle inequality for finitely many numbers in the mean square.

```lean
theorem PhyslibColdAtoms.Scattering.sqrt_sum_add_sq_le.{u_2} {ι : Type u_2} [Fintype ι] {α β : ι → ℝ} :
  √(∑ i, (α i + β i) ^ 2) ≤ √(∑ i, α i ^ 2) + √(∑ i, β i ^ 2)
```

### `PhyslibColdAtoms.Scattering.sqrt_sum_sq_le`

A sum over the ways into each state, in the mean square.

```lean
theorem PhyslibColdAtoms.Scattering.sqrt_sum_sq_le.{u_2} {ι : Type u_2} [Fintype ι] {c : ι → ι → ℝ}
  (c0 : ∀ (i j : ι), 0 ≤ c i j) {C : ℝ} (row : ∀ (i : ι), ∑ j, c i j ≤ C)
  (col : ∀ (j : ι), ∑ i, c i j ≤ C) (C0 : 0 ≤ C) (x : ι → ℝ) :
  √(∑ i, (∑ j, c i j * x j) ^ 2) ≤ C * √(∑ j, x j ^ 2)
```

Hypotheses:

- `c0 : ∀ (i j : ι), 0 ≤ c i j`
- `row : ∀ (i : ι), ∑ j, c i j ≤ C`
- `col : ∀ (j : ι), ∑ i, c i j ≤ C`
- `C0 : 0 ≤ C`

### `PhyslibColdAtoms.Scattering.norm_le_sizeOf₂`

```lean
theorem PhyslibColdAtoms.Scattering.norm_le_sizeOf₂.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] {ι : Type u_2}
  [Fintype ι] (a : ι → ↥(PhyslibColdAtoms.Scattering.Packet S)) (i : ι) :
  ‖a i‖ ≤ PhyslibColdAtoms.Scattering.sizeOf₂ a
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
