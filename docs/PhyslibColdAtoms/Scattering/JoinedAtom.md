# An atom with further states

Module `PhyslibColdAtoms.Scattering.JoinedAtom`, source [`PhyslibColdAtoms/Scattering/JoinedAtom.lean`](../../../PhyslibColdAtoms/Scattering/JoinedAtom.lean).

## Overview

The part of the light that turns against an atom takes it to states that the rest of the light doesn't reach. This file adds such states to an atom in light, together with all that couples them to each other. They change nothing in the bounds on the light.

## Key results

* `Lasers.side` : two sets of states that don't see each other.
* `LightAtom.Further` : further states, `LightAtom.join` : the atom with them.
* `LightAtom.Beams.join`, `LightAtom.Even.join`, `LightAtom.join_off` : **the bounds on the light stay as they are.**

## Hypotheses

None beyond those of `LightAtom`.

## A. States side by side

### `PhyslibColdAtoms.Scattering.Lasers.side`

**Two sets of states that don't see each other.**

```lean
def PhyslibColdAtoms.Scattering.Lasers.side.{u_1, u_2, u_3} {ε₁ : Type u_1} {ε₂ : Type u_2}
  {S : Type u_3} (P : PhyslibColdAtoms.Scattering.Lasers ε₁ S)
  (Q : PhyslibColdAtoms.Scattering.Lasers ε₂ S) : PhyslibColdAtoms.Scattering.Lasers (ε₁ ⊕ ε₂) S
```

Definition:

```lean
def Lasers.side (P : Lasers ε₁ S) (Q : Lasers ε₂ S) : Lasers (ε₁ ⊕ ε₂) S where
  energy := Sum.elim P.energy Q.energy
  strength i j s :=
    match i, j with
    | .inl e, .inl e' => P.strength e e' s
    | .inr e, .inr e' => Q.strength e e' s
    | _, _ => 0
  profile i j v :=
    match i, j with
    | .inl e, .inl e' => P.profile e e' v
    | .inr e, .inr e' => Q.profile e e' v
    | _, _ => 0
```

### `PhyslibColdAtoms.Scattering.through_side`

Each set of states changes by itself.

```lean
theorem PhyslibColdAtoms.Scattering.through_side.{u_1, u_2, u_3} {ε₁ : Type u_1} {ε₂ : Type u_2}
  {S : Type u_3} {P : PhyslibColdAtoms.Scattering.Lasers ε₁ S}
  {Q : PhyslibColdAtoms.Scattering.Lasers ε₂ S} [Fintype ε₁] [Fintype ε₂] (s : ℝ) (v : S)
  (y : ε₁ ⊕ ε₂ → ℂ) :
  PhyslibColdAtoms.Scattering.through
      (fun i j => (P.side Q).strength i j s * (P.side Q).profile i j v) y =
    Sum.elim
      (PhyslibColdAtoms.Scattering.through (fun i j => P.strength i j s * P.profile i j v) fun e =>
        y (Sum.inl e))
      (PhyslibColdAtoms.Scattering.through (fun i j => Q.strength i j s * Q.profile i j v) fun e =>
        y (Sum.inr e))
```

### `PhyslibColdAtoms.Scattering.norm_vec_elim_sq`

```lean
theorem PhyslibColdAtoms.Scattering.norm_vec_elim_sq.{u_1, u_2} {ε₁ : Type u_1} {ε₂ : Type u_2} [Fintype ε₁]
  [Fintype ε₂] (y : ε₁ → ℂ) (z : ε₂ → ℂ) :
  ‖PhyslibColdAtoms.Scattering.vec (Sum.elim y z)‖ ^ 2 =
    ‖PhyslibColdAtoms.Scattering.vec y‖ ^ 2 + ‖PhyslibColdAtoms.Scattering.vec z‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.norm_through_side_le`

Both sets of states change at most at the rate `a`, so all of them do.

```lean
theorem PhyslibColdAtoms.Scattering.norm_through_side_le.{u_1, u_2, u_3} {ε₁ : Type u_1} {ε₂ : Type u_2}
  {S : Type u_3} {P : PhyslibColdAtoms.Scattering.Lasers ε₁ S}
  {Q : PhyslibColdAtoms.Scattering.Lasers ε₂ S} [Fintype ε₁] [Fintype ε₂] {a : ℝ} (a0 : 0 ≤ a)
  {s : ℝ} {v : S}
  (hP :
    ∀ (y : ε₁ → ℂ),
      ‖PhyslibColdAtoms.Scattering.vec
            (PhyslibColdAtoms.Scattering.through (fun i j => P.strength i j s * P.profile i j v)
              y)‖ ≤
        a * ‖PhyslibColdAtoms.Scattering.vec y‖)
  (hQ :
    ∀ (y : ε₂ → ℂ),
      ‖PhyslibColdAtoms.Scattering.vec
            (PhyslibColdAtoms.Scattering.through (fun i j => Q.strength i j s * Q.profile i j v)
              y)‖ ≤
        a * ‖PhyslibColdAtoms.Scattering.vec y‖)
  (y : ε₁ ⊕ ε₂ → ℂ) :
  ‖PhyslibColdAtoms.Scattering.vec
        (PhyslibColdAtoms.Scattering.through
          (fun i j => (P.side Q).strength i j s * (P.side Q).profile i j v) y)‖ ≤
    a * ‖PhyslibColdAtoms.Scattering.vec y‖
```

Hypotheses:

- `a0 : 0 ≤ a`
- `hP : ∀ (y : ε₁ → ℂ), ‖PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.through (fun i j => P.strength i j s * P.profile i j v) y)‖ ≤ a * ‖PhyslibColdAtoms.Scattering.vec y‖`
- `hQ : ∀ (y : ε₂ → ℂ), ‖PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.through (fun i j => Q.strength i j s * Q.profile i j v) y)‖ ≤ a * ‖PhyslibColdAtoms.Scattering.vec y‖`

### `PhyslibColdAtoms.Scattering.PassOn.side`

The excited states don't go on to the further ones.

```lean
theorem PhyslibColdAtoms.Scattering.PassOn.side.{u_1, u_2, u_3} {ε₁ : Type u_1} {ε₂ : Type u_2}
  {S : Type u_3} {P : PhyslibColdAtoms.Scattering.Lasers ε₁ S}
  {Q : PhyslibColdAtoms.Scattering.Lasers ε₂ S} [Fintype ε₁] [Fintype ε₂] {m : ε₁ → Option ℤ}
  {s : ℝ} {v : S} {β : ℝ}
  (h : PhyslibColdAtoms.Scattering.PassOn m (fun i j => P.strength i j s * P.profile i j v) β) :
  PhyslibColdAtoms.Scattering.PassOn (Sum.elim m fun x => none)
    (fun i j => (P.side Q).strength i j s * (P.side Q).profile i j v) β
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.PassOn m (fun i j => P.strength i j s * P.profile i j v) β`

### `PhyslibColdAtoms.Scattering.uniform_side`

```lean
theorem PhyslibColdAtoms.Scattering.uniform_side.{u_1, u_2, u_3} {ε₁ : Type u_1} {ε₂ : Type u_2}
  {S : Type u_3} {P : PhyslibColdAtoms.Scattering.Lasers ε₁ S}
  {Q : PhyslibColdAtoms.Scattering.Lasers ε₂ S} [UniformSpace S]
  (hP : ∀ (i j : ε₁), UniformContinuous (P.profile i j))
  (hQ : ∀ (i j : ε₂), UniformContinuous (Q.profile i j)) (i j : ε₁ ⊕ ε₂) :
  UniformContinuous ((P.side Q).profile i j)
```

Hypotheses:

- `hP : ∀ (i j : ε₁), UniformContinuous (P.profile i j)`
- `hQ : ∀ (i j : ε₂), UniformContinuous (Q.profile i j)`

### `PhyslibColdAtoms.Scattering.Lasers.OneAtom.mono`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.OneAtom.mono.{u_1, u_3} {ε₁ : Type u_1} {S : Type u_3}
  {P : PhyslibColdAtoms.Scattering.Lasers ε₁ S} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ε₁] {A A' B B' : ℝ}
  (h : P.OneAtom A B) (hA : A ≤ A') (hB : B ≤ B') : P.OneAtom A' B'
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `h : P.OneAtom A B`
- `hA : A ≤ A'`
- `hB : B ≤ B'`

### `PhyslibColdAtoms.Scattering.Lasers.OneAtom.side`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.OneAtom.side.{u_1, u_2, u_3} {ε₁ : Type u_1} {ε₂ : Type u_2}
  {S : Type u_3} {P : PhyslibColdAtoms.Scattering.Lasers ε₁ S}
  {Q : PhyslibColdAtoms.Scattering.Lasers ε₂ S} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [MeasurableSpace S] [BorelSpace S] [Fintype ε₁] [Fintype ε₂] {A B : ℝ}
  (hP : P.OneAtom A B) (hQ : Q.OneAtom A B) : (P.side Q).OneAtom A B
```

Hypotheses:

- `[FiniteDimensional ℝ S]`
- `[BorelSpace S]`
- `hP : P.OneAtom A B`
- `hQ : Q.OneAtom A B`

## B. The atom

### `PhyslibColdAtoms.Scattering.LightAtom.Further`

**Further states of an atom**, with their energies and all that couples them to each other during the two pulses.

```lean
structure PhyslibColdAtoms.Scattering.LightAtom.Further (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (F : Type) : Type
```

Definition:

```lean
structure Further (A : FlyingAtom) (F : Type) where
  around : Lasers F Space3
  around' : ℝ → Lasers F Space3
  energy_eq : ∀ φ, (around' φ).energy = around.energy
  free : ∀ e, FlyingAtom.Kinetic₁ A.c (around.energy e)
```

### `PhyslibColdAtoms.Scattering.Rungs.join`

```lean
theorem PhyslibColdAtoms.Scattering.Rungs.join {ρ ε F : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  (R : PhyslibColdAtoms.Scattering.Rungs r m) :
  PhyslibColdAtoms.Scattering.Rungs r (Sum.elim m fun x => none)
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Rungs r m`

### `PhyslibColdAtoms.Scattering.LightAtom.join`

**The atom with further states.**

```lean
def PhyslibColdAtoms.Scattering.LightAtom.join {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ ε F : Type} {r : ρ → ℤ} {m : ε → Option ℤ} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  (f : PhyslibColdAtoms.Scattering.LightAtom.Further A F) :
  PhyslibColdAtoms.Scattering.LightAtom A r (Sum.elim m fun x => none)
```

Definition:

```lean
def join (ℓ : LightAtom A r m) (f : Further A F) : LightAtom A r (Sum.elim m fun _ : F => none) where
  photon := ℓ.photon
  mirror := ℓ.mirror
  split := ℓ.split
  same := ℓ.same
  rungs := ℓ.rungs.join
  mirror_eq := ℓ.mirror_eq
  split_eq := ℓ.split_eq
  around := ℓ.around.side f.around
  around' φ := (ℓ.around' φ).side (f.around' φ)
  energy_eq φ := by simp only [Lasers.side, ℓ.energy_eq, f.energy_eq]
  free e := by
    rcases e with e | e
    exacts [ℓ.free e, f.free e]
  excited e k h κ := by
    rcases e with e | e
    · exact ℓ.excited e k h κ
    · simp at h
```

### `PhyslibColdAtoms.Scattering.LightAtom.join_off`

The pulses are off by as much as before.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.join_off {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ ε F : Type} {r : ρ → ℤ} {m : ε → Option ℤ} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  {f : PhyslibColdAtoms.Scattering.LightAtom.Further A F} (w w' V β Y : ℝ) :
  (ℓ.join f).off w w' V β Y = ℓ.off w w' V β Y
```

### `PhyslibColdAtoms.Scattering.LightAtom.Beams.join`

**The bounds on the light hold for the atom with the further states.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Beams.join {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ ε F : Type} {r : ρ → ℤ} {m : ε → Option ℤ} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  {f : PhyslibColdAtoms.Scattering.LightAtom.Further A F} [Fintype ε] [Fintype F]
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : ℓ.Beams D₁ B w w' V β Y gM gS)
  (tame : ∀ (φ : ℝ), ∃ M, f.around.OneAtom M (max 1 B) ∧ (f.around' φ).OneAtom M (max 1 B)) :
  (ℓ.join f).Beams D₁ B w w' V β Y gM gS
```

Hypotheses:

- `c : ℓ.Beams D₁ B w w' V β Y gM gS`
- `tame : ∀ (φ : ℝ), ∃ M, f.around.OneAtom M (max 1 B) ∧ (f.around' φ).OneAtom M (max 1 B)`

### `PhyslibColdAtoms.Scattering.LightAtom.Even.join`

The profiles stay uniformly continuous.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Even.join {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ ε F : Type} {r : ρ → ℤ} {m : ε → Option ℤ} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  {f : PhyslibColdAtoms.Scattering.LightAtom.Further A F} (h : ℓ.Even)
  (h₁ : ∀ (i j : F), UniformContinuous (f.around.profile i j))
  (h₂ : ∀ (φ : ℝ) (i j : F), UniformContinuous ((f.around' φ).profile i j)) : (ℓ.join f).Even
```

Hypotheses:

- `h : ℓ.Even`
- `h₁ : ∀ (i j : F), UniformContinuous (f.around.profile i j)`
- `h₂ : ∀ (φ : ℝ) (i j : F), UniformContinuous ((f.around' φ).profile i j)`
