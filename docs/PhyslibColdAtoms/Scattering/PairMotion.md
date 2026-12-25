# Two atoms in their laser beams

Module `PhyslibColdAtoms.Scattering.PairMotion`, source [`PhyslibColdAtoms/Scattering/PairMotion.lean`](../../../PhyslibColdAtoms/Scattering/PairMotion.lean).

## Overview

Each atom of a pair has laser beams of its own. The equation of motion of both atoms together is again one of `Lasers`, with the momenta of both atoms as the variable.

## Key results

* `Both` : the momenta of two atoms, with the Euclidean norm.
* `pairLasers` : the lasers of both atoms.
* `pairLasers_flies` : the velocities of both atoms.
* `pairLasers_turns` : **the matrix of the pair is the product of the matrices of the two atoms.**

## Hypotheses

The atoms don't act on each other any more during the pulses.

## A. The equation of motion of two atoms

### `PhyslibColdAtoms.Scattering.Both`

The momenta of two atoms, or their places.

```lean
abbrev PhyslibColdAtoms.Scattering.Both.{u_1, u_2} (S₁ : Type u_1) (S₂ : Type u_2) : Type (max u_2 u_1)
```

Definition:

```lean
abbrev Both := WithLp 2 (S₁ × S₂)
```

### `PhyslibColdAtoms.Scattering.measurable_both`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_both.{u_1, u_2} {S₁ : Type u_1} {S₂ : Type u_2}
  [MeasurableSpace S₁] [MeasurableSpace S₂] :
  (Measurable fun κ => WithLp.fst κ) ∧ Measurable fun κ => WithLp.snd κ
```

### `PhyslibColdAtoms.Scattering.pairLasers`

**Each atom in its own beam**: the pulses of the first atom leave the state of the second one alone, and the other way round.

```lean
def PhyslibColdAtoms.Scattering.pairLasers.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  {ι₁ : Type u_3} {ι₂ : Type u_4} [DecidableEq ι₁] [DecidableEq ι₂]
  (L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁) (L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂) :
  PhyslibColdAtoms.Scattering.Lasers (ι₁ × ι₂) (PhyslibColdAtoms.Scattering.Both S₁ S₂)
```

Definition:

```lean
noncomputable def pairLasers (L₁ : Lasers ι₁ S₁) (L₂ : Lasers ι₂ S₂) : Lasers (ι₁ × ι₂) (Both S₁ S₂) where
  energy i κ := L₁.energy i.1 κ.fst + L₂.energy i.2 κ.snd
  strength i j s := if i.2 = j.2 then L₁.strength i.1 j.1 s else if i.1 = j.1 then L₂.strength i.2 j.2 s else 0
  profile i j v := if i.2 = j.2 then L₁.profile i.1 j.1 v.fst else L₂.profile i.2 j.2 v.snd
```

### `PhyslibColdAtoms.Scattering.Lasers.Regular.mono`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Regular.mono.{u_1, u_3} {S₁ : Type u_1} [NormedAddCommGroup S₁]
  {ι₁ : Type u_3} {L : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {A B A' B' : ℝ} (h : L.Regular A B)
  (hA : A ≤ A') (hB : B ≤ B') : L.Regular A' B'
```

Hypotheses:

- `h : L.Regular A B`
- `hA : A ≤ A'`
- `hB : B ≤ B'`

### `PhyslibColdAtoms.Scattering.pairLasers_regular`

```lean
theorem PhyslibColdAtoms.Scattering.pairLasers_regular.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [NormedAddCommGroup S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [DecidableEq ι₁]
  [DecidableEq ι₂] {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {A B : ℝ} (hA : 0 ≤ A) (h₁ : L₁.Regular A B)
  (h₂ : L₂.Regular A B) : (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Regular A B
```

Hypotheses:

- `hA : 0 ≤ A`
- `h₁ : L₁.Regular A B`
- `h₂ : L₂.Regular A B`

### `PhyslibColdAtoms.Scattering.pairLasers_flies`

```lean
theorem PhyslibColdAtoms.Scattering.pairLasers_flies.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [MeasurableSpace S₁] [NormedAddCommGroup S₂]
  [InnerProductSpace ℝ S₂] [MeasurableSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4}
  {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁} {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂}
  [DecidableEq ι₁] [DecidableEq ι₂] {v₁ : ι₁ → S₁ → S₁} {v₂ : ι₂ → S₂ → S₂} (h₁ : L₁.Flies v₁)
  (h₂ : L₂.Flies v₂) :
  (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Flies fun i κ =>
    WithLp.toLp 2 (v₁ i.1 (WithLp.fst κ), v₂ i.2 (WithLp.snd κ))
```

Hypotheses:

- `h₁ : L₁.Flies v₁`
- `h₂ : L₂.Flies v₂`

### `PhyslibColdAtoms.Scattering.pairLasers_turns`

**Two atoms at known places turn one by one**: the matrix of the pair is the product of the two matrices.

```lean
theorem PhyslibColdAtoms.Scattering.pairLasers_turns.{u_1, u_2, u_3, u_4} {S₁ : Type u_1} {S₂ : Type u_2}
  [MeasurableSpace S₁] [MeasurableSpace S₂] {ι₁ : Type u_3} {ι₂ : Type u_4} [Fintype ι₁]
  [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] {L₁ : PhyslibColdAtoms.Scattering.Lasers ι₁ S₁}
  {L₂ : PhyslibColdAtoms.Scattering.Lasers ι₂ S₂} {u₁ : S₁ → S₁} {u₂ : S₂ → S₂} {σ₀ σ₁ : ℝ}
  {W₁ : ℝ → S₁ → Matrix ι₁ ι₁ ℂ} {W₂ : ℝ → S₂ → Matrix ι₂ ι₂ ℂ} (h₁ : L₁.Turns u₁ σ₀ σ₁ W₁)
  (h₂ : L₂.Turns u₂ σ₀ σ₁ W₂) (z₁ : ∀ (i : ι₁) (s : ℝ), L₁.strength i i s = 0)
  (z₂ : ∀ (i : ι₂) (s : ℝ), L₂.strength i i s = 0) :
  (PhyslibColdAtoms.Scattering.pairLasers L₁ L₂).Turns
    (fun κ => WithLp.toLp 2 (u₁ (WithLp.fst κ), u₂ (WithLp.snd κ))) σ₀ σ₁ fun s κ =>
    Matrix.of fun i j => W₁ s (WithLp.fst κ) i.1 j.1 * W₂ s (WithLp.snd κ) i.2 j.2
```

Hypotheses:

- `h₁ : L₁.Turns u₁ σ₀ σ₁ W₁`
- `h₂ : L₂.Turns u₂ σ₀ σ₁ W₂`
- `z₁ : ∀ (i : ι₁) (s : ℝ), L₁.strength i i s = 0`
- `z₂ : ∀ (i : ι₂) (s : ℝ), L₂.strength i i s = 0`
