# An atom in beams of light and in the quantum field of all other light

Module `PhyslibColdAtoms.Scattering.LightField`, source [`PhyslibColdAtoms/Scattering/LightField.lean`](../../../PhyslibColdAtoms/Scattering/LightField.lean).

## Overview

An excited atom emits photons. This file adds the modes of the light field that hold these photons, any finite number of them, with a momentum, a frequency and a coupling for each. The field starts empty. An atom that has emitted a photon
recoils, may take the photon back, and feels the beams as before, so that it can emit again.

## Key results

* `FieldModes` : the modes of the field.
* `FieldModes.emit` : the matrix elements for the emission of a photon, with the factor `√(n + 1)`.
* `FieldModes.around` : the energies and couplings of all states of the atom with photons, `FieldModes.around_oneAtom`.
* `FieldModes.passOn` : **the excited atom in the empty field goes on to others at most at the rate `√(∑ |g_k|²)`**.
* `atomInField` : a flying atom in the beams of light and in the field.

## Hypotheses

A finite number of modes with at most `N` photons in each, the rotating-wave approximation, and plane waves for the modes. The rate `√(∑ |g_k|²)` isn't the decay rate of the excited state, which it may exceed by far: it bounds how fast the
excited state can change at all.

## A. The field

### `PhyslibColdAtoms.Scattering.FieldModes`

**Modes of the light field**: the momentum of a photon in each, how far its frequency is above the resonance of the atom, and the coupling to the atom.

```lean
structure PhyslibColdAtoms.Scattering.FieldModes (K : Type) : Type
```

Definition:

```lean
structure FieldModes (K : Type) where
  momentum : K → Space3
  offset : K → ℝ
  g : K → ℂ
```

### `PhyslibColdAtoms.Scattering.Photons`

The numbers of photons in the modes, at most `N` in each.

```lean
abbrev PhyslibColdAtoms.Scattering.Photons (K : Type) (N : ℕ) : Type
```

Definition:

```lean
abbrev Photons (K : Type) (N : ℕ) : Type := K → Fin (N + 1)
```

### `PhyslibColdAtoms.Scattering.Added`

`n'` has one photon more than `n`, in the mode `k`.

```lean
def PhyslibColdAtoms.Scattering.Added {K : Type} [DecidableEq K] {N : ℕ} (k : K)
  (n' n : PhyslibColdAtoms.Scattering.Photons K N) : Prop
```

Definition:

```lean
def Added (k : K) (n' n : Photons K N) : Prop := ∀ j, (n' j : ℕ) = n j + if j = k then 1 else 0
```

### `PhyslibColdAtoms.Scattering.instDecidableAdded`

```lean
instance PhyslibColdAtoms.Scattering.instDecidableAdded {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  (k : K) (n' n : PhyslibColdAtoms.Scattering.Photons K N) :
  Decidable (PhyslibColdAtoms.Scattering.Added k n' n)
```

Definition:

```lean
instance (k : K) (n' n : Photons K N) : Decidable (Added k n' n) := by unfold Added; infer_instance
```

### `PhyslibColdAtoms.Scattering.Added.unique_mode`

```lean
theorem PhyslibColdAtoms.Scattering.Added.unique_mode {K : Type} [DecidableEq K] {N : ℕ} {k k' : K}
  {n' n : PhyslibColdAtoms.Scattering.Photons K N} (h : PhyslibColdAtoms.Scattering.Added k n' n)
  (h' : PhyslibColdAtoms.Scattering.Added k' n' n) : k = k'
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Added k n' n`
- `h' : PhyslibColdAtoms.Scattering.Added k' n' n`

### `PhyslibColdAtoms.Scattering.Added.unique_state`

```lean
theorem PhyslibColdAtoms.Scattering.Added.unique_state {K : Type} [DecidableEq K] {N : ℕ} {k : K}
  {n' n'' n : PhyslibColdAtoms.Scattering.Photons K N}
  (h : PhyslibColdAtoms.Scattering.Added k n' n) (h' : PhyslibColdAtoms.Scattering.Added k n'' n) :
  n' = n''
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Added k n' n`
- `h' : PhyslibColdAtoms.Scattering.Added k n'' n`

### `PhyslibColdAtoms.Scattering.not_added_self`

```lean
theorem PhyslibColdAtoms.Scattering.not_added_self {K : Type} [DecidableEq K] {N : ℕ} (k : K)
  (n : PhyslibColdAtoms.Scattering.Photons K N) : ¬PhyslibColdAtoms.Scattering.Added k n n
```

### `PhyslibColdAtoms.Scattering.FieldModes.emit`

**The emission of a photon**: the matrix element from the numbers `n` to the numbers `n'`.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.emit {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (n' n : PhyslibColdAtoms.Scattering.Photons K N) :
  ℂ
```

Definition:

```lean
noncomputable def emit (n' n : Photons K N) : ℂ := ∑ k, if Added k n' n then conj (M.g k) * (√((n k : ℕ) + 1) : ℝ) else 0
```

### `PhyslibColdAtoms.Scattering.FieldModes.emit_self`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.emit_self {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (n : PhyslibColdAtoms.Scattering.Photons K N) :
  M.emit n n = 0
```

### `PhyslibColdAtoms.Scattering.FieldModes.rate`

How fast an excited atom in the empty field can change.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.rate {K : Type} [Fintype K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) : ℝ
```

Definition:

```lean
noncomputable def rate : ℝ := √(∑ k, ‖M.g k‖ ^ 2)
```

### `PhyslibColdAtoms.Scattering.FieldModes.rate_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.rate_nonneg {K : Type} [Fintype K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) : 0 ≤ M.rate
```

### `PhyslibColdAtoms.Scattering.FieldModes.sum_emit_le`

The total rate into the states with one photon.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.sum_emit_le {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) : ∑ n', ‖M.emit n' 0‖ ^ 2 ≤ M.rate ^ 2
```

## B. The atom with photons

### `PhyslibColdAtoms.Scattering.Dressed`

**The states of an atom that aren't in the plain ladder**: the excited atom on the rungs `X` with any photons, and the atom in its ground state on the rungs `Γ` with at least one photon.

```lean
abbrev PhyslibColdAtoms.Scattering.Dressed (X Γ K : Type) (N : ℕ) : Type
```

Definition:

```lean
abbrev Dressed (X Γ K : Type) (N : ℕ) : Type := (X × Photons K N) ⊕ (Γ × {n : Photons K N // n ≠ 0})
```

### `PhyslibColdAtoms.Scattering.dressedRung`

The beams reach the excited states without photons from the plain ladder.

```lean
def PhyslibColdAtoms.Scattering.dressedRung {K : Type} [Fintype K] {N : ℕ} {X Γ : Type} (x : X → ℤ) :
  PhyslibColdAtoms.Scattering.Dressed X Γ K N → Option ℤ
```

Definition:

```lean
def dressedRung : Dressed X Γ K N → Option ℤ := Sum.elim (fun e => if e.2 = 0 then some (x e.1) else none) fun _ => none
```

### `PhyslibColdAtoms.Scattering.FieldModes.recoiled`

The momentum that an atom has got from the photons: one from the first beam for each that it has emitted, less those of the emitted photons.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.recoiled {K : Type} [Fintype K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (photon : PhyslibColdAtoms.Scattering.Space3)
  (n : PhyslibColdAtoms.Scattering.Photons K N) : PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def recoiled (photon : Space3) (n : Photons K N) : Space3 := ∑ k, ((n k : ℕ) : ℝ) • (photon - M.momentum k)
```

### `PhyslibColdAtoms.Scattering.FieldModes.photonEnergy`

The energy of the photons over `ħ`, in the frame that turns with the light, `D` above the resonance.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.photonEnergy {K : Type} [Fintype K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (D : ℝ)
  (n : PhyslibColdAtoms.Scattering.Photons K N) : ℝ
```

Definition:

```lean
noncomputable def photonEnergy (D : ℝ) (n : Photons K N) : ℝ := ∑ k, ((n k : ℕ) : ℝ) * (M.offset k - D)
```

### `PhyslibColdAtoms.Scattering.FieldModes.energies`

The energies of all states over `ħ`.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.energies {K : Type} [Fintype K] {N : ℕ} {X Γ : Type}
  (x : X → ℤ) (γ : Γ → ℤ) (M : PhyslibColdAtoms.Scattering.FieldModes K)
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (photon : PhyslibColdAtoms.Scattering.Space3)
  (D : ℝ) : PhyslibColdAtoms.Scattering.Dressed X Γ K N → PhyslibColdAtoms.Scattering.Space3 → ℝ
```

Definition:

```lean
noncomputable def energies (A : FlyingAtom) (photon : Space3) (D : ℝ) : Dressed X Γ K N → Space3 → ℝ :=
  Sum.elim (fun e κ => A.c * ‖κ + A.p + (x e.1 : ℝ) • (A.p' - A.p) + photon + M.recoiled photon e.2‖ ^ 2 - x e.1 * A.freq - D + M.photonEnergy D e.2)
    fun a κ => A.c * ‖κ + A.p + (γ a.1 : ℝ) • (A.p' - A.p) + M.recoiled photon a.2.1‖ ^ 2 - γ a.1 * A.freq + M.photonEnergy D a.2.1
```

### `PhyslibColdAtoms.Scattering.FieldModes.link`

The coupling of the excited atom `e` to the atom `a` in its ground state: by the beams when the photons stay, and by the emission of a photon on the same rung.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.link {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {X Γ : Type} (x : X → ℤ) (γ : Γ → ℤ) (M : PhyslibColdAtoms.Scattering.FieldModes K)
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ T s₀ s : ℝ)
  (e : X × PhyslibColdAtoms.Scattering.Photons K N) (a : Γ × { n // n ≠ 0 }) : ℂ
```

Definition:

```lean
noncomputable def link (F : LightFields) (φ₁ φ₂ T s₀ s : ℝ) (e : X × Photons K N) (a : Γ × {n : Photons K N // n ≠ 0}) : ℂ :=
  (if e.2 = a.2.1 then F.amp φ₁ φ₂ (x e.1) (γ a.1) * ((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ) else 0) + if γ a.1 = x e.1 then conj (M.emit a.2.1 e.2) else 0
```

### `PhyslibColdAtoms.Scattering.FieldModes.around`

**All that couples these states to each other**: the pulse with the profile `h` of the fields, and the emission of photons, which goes on at all times and is the same everywhere.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.around {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {X Γ : Type} (x : X → ℤ) (γ : Γ → ℤ) (M : PhyslibColdAtoms.Scattering.FieldModes K)
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ T s₀ : ℝ)
  (h : PhyslibColdAtoms.Scattering.Space3 → ℝ) (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (photon : PhyslibColdAtoms.Scattering.Space3) (D : ℝ) :
  PhyslibColdAtoms.Scattering.Lasers (PhyslibColdAtoms.Scattering.Dressed X Γ K N)
    PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def around (F : LightFields) (φ₁ φ₂ T s₀ : ℝ) (h : Space3 → ℝ) (A : FlyingAtom) (photon : Space3) (D : ℝ) : Lasers (Dressed X Γ K N) Space3 where
  energy := M.energies x γ A photon D
  strength i j s :=
    match i, j with
    | .inl e, .inr a => M.link x γ F φ₁ φ₂ T s₀ s e a
    | .inr a, .inl e => conj (M.link x γ F φ₁ φ₂ T s₀ s e a)
    | _, _ => 0
  profile i j v :=
    match i, j with
    | .inl e, .inr a => ((if e.2 = a.2.1 then h v else 1 : ℝ) : ℂ)
    | .inr a, .inl e => ((if e.2 = a.2.1 then h v else 1 : ℝ) : ℂ)
    | _, _ => 0
```

### `PhyslibColdAtoms.Scattering.FieldModes.around_oneAtom`

**These are proper lasers** for any beams with a bounded profile.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.around_oneAtom {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {X Γ : Type} {x : X → ℤ} {γ : Γ → ℤ} (M : PhyslibColdAtoms.Scattering.FieldModes K)
  {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ T s₀ : ℝ}
  {h : PhyslibColdAtoms.Scattering.Space3 → ℝ} {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {photon : PhyslibColdAtoms.Scattering.Space3} {D : ℝ} [Fintype X] [Fintype Γ] {B : ℝ} (hB : 1 ≤ B)
  (ch : Continuous h) (hh : ∀ (v : PhyslibColdAtoms.Scattering.Space3), |h v| ≤ B) :
  ∃ A₀, (PhyslibColdAtoms.Scattering.FieldModes.around x γ M F φ₁ φ₂ T s₀ h A photon D).OneAtom A₀ B
```

Hypotheses:

- `hB : 1 ≤ B`
- `ch : Continuous h`
- `hh : ∀ (v : PhyslibColdAtoms.Scattering.Space3), |h v| ≤ B`

### `PhyslibColdAtoms.Scattering.FieldModes.through_around`

An excited atom in the empty field emits one photon and stays on its rung.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.through_around {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {X Γ : Type} {x : X → ℤ} {γ : Γ → ℤ} (M : PhyslibColdAtoms.Scattering.FieldModes K)
  {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ T s₀ : ℝ}
  {h : PhyslibColdAtoms.Scattering.Space3 → ℝ} {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {photon : PhyslibColdAtoms.Scattering.Space3} {D : ℝ} [Fintype X] [Fintype Γ] (s : ℝ)
  (v : PhyslibColdAtoms.Scattering.Space3) {y : PhyslibColdAtoms.Scattering.Dressed X Γ K N → ℂ}
  (hy :
    ∀ (e : PhyslibColdAtoms.Scattering.Dressed X Γ K N),
      PhyslibColdAtoms.Scattering.dressedRung x e = none → y e = 0)
  (i : PhyslibColdAtoms.Scattering.Dressed X Γ K N) :
  PhyslibColdAtoms.Scattering.through
      (fun i j =>
        (PhyslibColdAtoms.Scattering.FieldModes.around x γ M F φ₁ φ₂ T s₀ h A photon D).strength i j
            s *
          (PhyslibColdAtoms.Scattering.FieldModes.around x γ M F φ₁ φ₂ T s₀ h A photon D).profile i
            j v)
      y i =
    Sum.elim (fun x => 0)
      (fun a => -Complex.I * (M.emit (↑a.2) 0 * ∑ b, if γ a.1 = x b then y (Sum.inl (b, 0)) else 0))
      i
```

Hypotheses:

- `hy : ∀ (e : PhyslibColdAtoms.Scattering.Dressed X Γ K N), PhyslibColdAtoms.Scattering.dressedRung x e = none → y e = 0`

### `PhyslibColdAtoms.Scattering.FieldModes.passOn`

**How fast the excited atom goes on to other states.** In the empty field it can only emit one photon, and this changes its amplitude at most at the rate `√(∑ |g_k|²)`.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.passOn {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {X Γ : Type} {x : X → ℤ} {γ : Γ → ℤ} (M : PhyslibColdAtoms.Scattering.FieldModes K)
  {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ T s₀ : ℝ}
  {h : PhyslibColdAtoms.Scattering.Space3 → ℝ} {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {photon : PhyslibColdAtoms.Scattering.Space3} {D : ℝ} [Fintype X] [Fintype Γ]
  (inj : Function.Injective γ) (injx : Function.Injective x) (s : ℝ)
  (v : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.PassOn (PhyslibColdAtoms.Scattering.dressedRung x)
    (fun i j =>
      (PhyslibColdAtoms.Scattering.FieldModes.around x γ M F φ₁ φ₂ T s₀ h A photon D).strength i j
          s *
        (PhyslibColdAtoms.Scattering.FieldModes.around x γ M F φ₁ φ₂ T s₀ h A photon D).profile i j
          v)
    M.rate
```

Hypotheses:

- `inj : Function.Injective γ`
- `injx : Function.Injective x`

### `PhyslibColdAtoms.Scattering.FieldModes.empty_field`

Without photons there is no recoil and no energy from them.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.empty_field {K : Type} [Fintype K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (photon : PhyslibColdAtoms.Scattering.Space3)
  (D : ℝ) : M.recoiled photon 0 = 0 ∧ M.photonEnergy D 0 = 0
```

### `PhyslibColdAtoms.Scattering.Rungs.dressed`

The field changes nothing in the rungs.

```lean
theorem PhyslibColdAtoms.Scattering.Rungs.dressed {K : Type} [Fintype K] {N : ℕ} {X Γ : Type} (x : X → ℤ)
  {ρ : Type} {r : ρ → ℤ} (R : PhyslibColdAtoms.Scattering.Rungs r fun b => some (x b)) :
  PhyslibColdAtoms.Scattering.Rungs r (PhyslibColdAtoms.Scattering.dressedRung x)
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Rungs r fun b => some (x b)`

### `PhyslibColdAtoms.Scattering.atomInField`

**A flying atom in the beams of light and in the quantum field.** The pulses are made of the beams `mirror` and `split`. The excited atom emits photons into the modes `M`, at all times during the two pulses and between their end and the end of
the times that `InTime` gives.

```lean
def PhyslibColdAtoms.Scattering.atomInField {K : Type} [Fintype K] [DecidableEq K] {X Γ : Type}
  (x : X → ℤ) {ρ : Type} {r : ρ → ℤ} (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (N : ℕ) (γ : Γ → ℤ)
  (photon : PhyslibColdAtoms.Scattering.Space3)
  (mirror split : PhyslibColdAtoms.Scattering.LightFields) (same : split.D = mirror.D)
  (R : PhyslibColdAtoms.Scattering.Rungs r fun b => some (x b))
  (mirror_eq :
    ∀ (s : ℝ), A.mirror.strength s = mirror.w₁ * mirror.w₂ * mirror.shape s ^ 2 / (2 * |mirror.D|))
  (split_eq :
    ∀ (s : ℝ), A.split.strength s = split.w₁ * split.w₂ * split.shape s ^ 2 / (2 * |split.D|)) :
  PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)
```

Definition:

```lean
noncomputable def atomInField {ρ : Type} {r : ρ → ℤ} (A : FlyingAtom) (M : FieldModes K) (N : ℕ) (γ : Γ → ℤ) (photon : Space3) (mirror split : LightFields) (same : split.D = mirror.D) (R : Rungs r fun b => some (x b))
    (mirror_eq : ∀ s, A.mirror.strength s = mirror.w₁ * mirror.w₂ * mirror.shape s ^ 2 / (2 * |mirror.D|)) (split_eq : ∀ s, A.split.strength s = split.w₁ * split.w₂ * split.shape s ^ 2 / (2 * |split.D|)) :
    LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x) where
  photon := photon
  mirror := mirror
  split := split
  same := same
  rungs := R.dressed
  mirror_eq := mirror_eq
  split_eq := split_eq
  around := M.around x γ mirror A.χ 0 A.mirror.duration 0 (fun v => √(A.mirrorProfile v)) A photon mirror.D
  around' φ := M.around x γ split (φ + A.freq * A.delay) 0 A.split.duration (A.mirror.duration + A.delay) (fun v => √(A.splitProfile v)) A photon mirror.D
  energy_eq _ := rfl
  free e := by
    rcases e with e | a
    · obtain ⟨b, c, h⟩ := FlyingAtom.kinetic₁_shift A.c (A.p + (x e.1 : ℝ) • (A.p' - A.p) + photon + M.recoiled photon e.2) (-(x e.1 * A.freq) - mirror.D + M.photonEnergy mirror.D e.2)
      refine ⟨b, c, fun κ => Eq.trans ?_ (h κ)⟩
      change A.c * ‖κ + A.p + (x e.1 : ℝ) • (A.p' - A.p) + photon + M.recoiled photon e.2‖ ^ 2 - x e.1 * A.freq - mirror.D + M.photonEnergy mirror.D e.2 = _
      simp only [← add_assoc]; ring
    · obtain ⟨b, c, h⟩ := FlyingAtom.kinetic₁_shift A.c (A.p + (γ a.1 : ℝ) • (A.p' - A.p) + M.recoiled photon a.2.1) (-(γ a.1 * A.freq) + M.photonEnergy mirror.D a.2.1)
      refine ⟨b, c, fun κ => Eq.trans ?_ (h κ)⟩
      change A.c * ‖κ + A.p + (γ a.1 : ℝ) • (A.p' - A.p) + M.recoiled photon a.2.1‖ ^ 2 - γ a.1 * A.freq + M.photonEnergy mirror.D a.2.1 = _
      simp only [← add_assoc]; ring
  excited e k he κ := by
    rcases e with ⟨b, n⟩ | a
    · by_cases h0 : n = 0
      · subst h0
        have hk : x b = k := by simpa [dressedRung] using he
        obtain ⟨e1, e2⟩ := M.empty_field (N := N) photon mirror.D
        change A.c * ‖κ + A.p + (x b : ℝ) • (A.p' - A.p) + photon + M.recoiled photon 0‖ ^ 2 - x b * A.freq - mirror.D + M.photonEnergy mirror.D 0 = _
        rw [e1, e2, hk, add_zero, add_zero]
      · simp [dressedRung, h0] at he
    · simp [dressedRung] at he
```

### `PhyslibColdAtoms.Scattering.LightAtom.InField`

The atom `ℓ` is in the quantum field with the modes `M` and at most `N` photons in each, on the rungs `x` when it is excited and `γ` when it is not. The first beam gives it the momentum `photon`.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.InField {K : Type} [Fintype K] [DecidableEq K] {X Γ ρ : Type}
  {r : ρ → ℤ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {N : ℕ} {x : X → ℤ}
  (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x))
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (γ : Γ → ℤ)
  (photon : PhyslibColdAtoms.Scattering.Space3) : Prop
```

Definition:

```lean
def LightAtom.InField {ρ : Type} {r : ρ → ℤ} {A : FlyingAtom} {N : ℕ} {x : X → ℤ} (ℓ : LightAtom A r (dressedRung (Γ := Γ) (K := K) (N := N) x)) (M : FieldModes K) (γ : Γ → ℤ) (photon : Space3) : Prop :=
  ∃ (mirror split : LightFields) (same : _) (R : _) (h : _) (h' : _), ℓ = atomInField x A M N γ photon mirror split same R h h'
```
