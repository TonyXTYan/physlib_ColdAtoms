# The lasers between any levels of an atom

Module `PhyslibColdAtoms.Scattering.LevelLasers`, source [`PhyslibColdAtoms/Scattering/LevelLasers.lean`](../../../PhyslibColdAtoms/Scattering/LevelLasers.lean).

## Overview

The steps near the resonance keep the block of a level, and so does the emission of photons into other modes. This file gives them for any finite number of levels. The levels in the block `0` are those of `LightField`.

## Key results

* `LightFields.dip_eq` : the electric field of the beams is the sum of the steps near the resonance, `LightFields.along`, and those far from it, `LightFields.against`.
* `FieldModes.levels` : the lasers for any levels, `FieldModes.levels_oneAtom`, `FieldModes.around_apply` : for those of `LightField` they are the lasers there.
* `FieldModes.norm_levels_le` : a bound that knows nothing of the frequency of the light.

## Hypotheses

A finite number of levels and of modes, and the emission near the resonance only.

## A. The steps that keep the block

### `PhyslibColdAtoms.Scattering.LightFields.along`

**The step near the resonance**: the atom goes up and takes up a photon.

```lean
def PhyslibColdAtoms.Scattering.LightFields.along {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  (a b : PhyslibColdAtoms.Scattering.Level K N) : ℂ
```

Definition:

```lean
noncomputable def LightFields.along (F : LightFields) (φ₁ φ₂ : ℝ) (a b : Level K N) : ℂ := if a.up then 0 else F.dip φ₁ φ₂ a b
```

### `PhyslibColdAtoms.Scattering.LightFields.dip_eq`

**The field of the beams is both kinds of steps together.**

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.dip_eq {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  (a b : PhyslibColdAtoms.Scattering.Level K N) :
  F.dip φ₁ φ₂ a b = F.along φ₁ φ₂ a b + F.against φ₁ φ₂ a b
```

### `PhyslibColdAtoms.Scattering.along_ne_zero`

```lean
theorem PhyslibColdAtoms.Scattering.along_ne_zero {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  {a b : PhyslibColdAtoms.Scattering.Level K N} (h : F.along φ₁ φ₂ a b ≠ 0) :
  a.up = false ∧ b.up = true ∧ b.block = a.block ∧ b.photons = a.photons
```

Hypotheses:

- `h : F.along φ₁ φ₂ a b ≠ 0`

### `PhyslibColdAtoms.Scattering.norm_dip_le'`

```lean
theorem PhyslibColdAtoms.Scattering.norm_dip_le' {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  (a b : PhyslibColdAtoms.Scattering.Level K N) : ‖F.dip φ₁ φ₂ a b‖ ≤ F.w₁ + F.w₂
```

### `PhyslibColdAtoms.Scattering.norm_along_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_along_le {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  (a b : PhyslibColdAtoms.Scattering.Level K N) : ‖F.along φ₁ φ₂ a b‖ ≤ F.w₁ + F.w₂
```

### `PhyslibColdAtoms.Scattering.along_eq`

On the rungs of a block these are the couplings of `LightBeams`.

```lean
theorem PhyslibColdAtoms.Scattering.along_eq {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) (b k n : ℤ)
  (p q : PhyslibColdAtoms.Scattering.Photons K N) :
  F.along φ₁ φ₂ { block := b, up := false, rung := n, photons := p }
      { block := b, up := true, rung := k, photons := q } =
    if p = q then F.amp φ₁ φ₂ k n else 0
```

### `PhyslibColdAtoms.Scattering.FieldModes.fall`

**The emission of a photon** takes the atom from the level `a` to the level `b`. The atom goes down, and the beams keep their photons.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.fall {K : Type} [Fintype K] {N : ℕ} [DecidableEq K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (a b : PhyslibColdAtoms.Scattering.Level K N) : ℂ
```

Definition:

```lean
noncomputable def fall (a b : Level K N) : ℂ := if a.up = true ∧ b.up = false ∧ b.block = a.block ∧ b.rung = a.rung then M.emit b.photons a.photons else 0
```

### `PhyslibColdAtoms.Scattering.FieldModes.fall_ne_zero`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.fall_ne_zero {K : Type} [Fintype K] {N : ℕ} [DecidableEq K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) {a b : PhyslibColdAtoms.Scattering.Level K N}
  (h : M.fall a b ≠ 0) :
  a.up = true ∧ b.up = false ∧ b.block = a.block ∧ b.rung = a.rung ∧ b.photons ≠ a.photons
```

Hypotheses:

- `h : M.fall a b ≠ 0`

### `PhyslibColdAtoms.Scattering.FieldModes.site_of_fall`

When it emits a photon the atom keeps the numbers of photons of the beams.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.site_of_fall {K : Type} [Fintype K] {N : ℕ} [DecidableEq K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) {a b : PhyslibColdAtoms.Scattering.Level K N}
  (h : M.fall a b ≠ 0) : b.site₁ = a.site₁ ∧ b.site₂ = a.site₂
```

Hypotheses:

- `h : M.fall a b ≠ 0`

### `PhyslibColdAtoms.Scattering.FieldModes.levelRate`

**The rates between the levels** at one time and place, where the field of the beams has the strength `y`: the steps near the resonance and the emission of photons.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.levelRate {K : Type} [Fintype K] {N : ℕ} [DecidableEq K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (F : PhyslibColdAtoms.Scattering.LightFields)
  (φ₁ φ₂ : ℝ) (y : ℂ) (a b : PhyslibColdAtoms.Scattering.Level K N) : ℂ
```

Definition:

```lean
noncomputable def levelRate (F : LightFields) (φ₁ φ₂ : ℝ) (y : ℂ) (a b : Level K N) : ℂ := (F.along φ₁ φ₂ b a + conj (F.along φ₁ φ₂ a b)) * y + (M.fall b a + conj (M.fall a b))
```

### `PhyslibColdAtoms.Scattering.FieldModes.levels`

**The lasers for the levels `level`**: a pulse with the profile `h` of the fields, and the emission of photons.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.levels.{u_1} {K : Type} [Fintype K] {N : ℕ} [DecidableEq K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) {ι : Type u_1}
  (level : ι → PhyslibColdAtoms.Scattering.Level K N) (F : PhyslibColdAtoms.Scattering.LightFields)
  (φ₁ φ₂ T s₀ : ℝ) (h : PhyslibColdAtoms.Scattering.Space3 → ℝ)
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (photon : PhyslibColdAtoms.Scattering.Space3)
  (D ω : ℝ) : PhyslibColdAtoms.Scattering.Lasers ι PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def levels (F : LightFields) (φ₁ φ₂ T s₀ : ℝ) (h : Space3 → ℝ) (A : FlyingAtom) (photon : Space3) (D ω : ℝ) : Lasers ι Space3 where
  energy i := M.levelEnergy A photon D ω (level i)
  strength i j s := (F.along φ₁ φ₂ (level j) (level i) + conj (F.along φ₁ φ₂ (level i) (level j))) * ((if s ∈ Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0 : ℝ) : ℂ) + (M.fall (level j) (level i) + conj (M.fall (level i) (level j)))
  profile i j v := ((if (level i).photons = (level j).photons then h v else 1 : ℝ) : ℂ)
```

### `PhyslibColdAtoms.Scattering.FieldModes.levels_apply`

The strength with the profile.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.levels_apply.{u_1} {K : Type} [Fintype K] {N : ℕ}
  [DecidableEq K] (M : PhyslibColdAtoms.Scattering.FieldModes K) {ι : Type u_1}
  {level : ι → PhyslibColdAtoms.Scattering.Level K N} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ T s₀ : ℝ} {h : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {photon : PhyslibColdAtoms.Scattering.Space3}
  {D ω : ℝ} (i j : ι) (s : ℝ) (v : PhyslibColdAtoms.Scattering.Space3) :
  (M.levels level F φ₁ φ₂ T s₀ h A photon D ω).strength i j s *
      (M.levels level F φ₁ φ₂ T s₀ h A photon D ω).profile i j v =
    M.levelRate F φ₁ φ₂ (↑(if s ∈ Set.Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0) * ↑(h v))
      (level i) (level j)
```

### `PhyslibColdAtoms.Scattering.FieldModes.levels_eq_zero`

**The lasers don't leave a block.**

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.levels_eq_zero.{u_1} {K : Type} [Fintype K] {N : ℕ}
  [DecidableEq K] (M : PhyslibColdAtoms.Scattering.FieldModes K) {ι : Type u_1}
  {level : ι → PhyslibColdAtoms.Scattering.Level K N} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ T s₀ : ℝ} {h : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {photon : PhyslibColdAtoms.Scattering.Space3}
  {D ω : ℝ} {i j : ι} (hb : (level i).block ≠ (level j).block) (s : ℝ) :
  (M.levels level F φ₁ φ₂ T s₀ h A photon D ω).strength i j s = 0
```

Hypotheses:

- `hb : (level i).block ≠ (level j).block`

### `PhyslibColdAtoms.Scattering.FieldModes.levelRate_symm`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.levelRate_symm {K : Type} [Fintype K] {N : ℕ} [DecidableEq K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} (y : ℂ) (hy : (starRingEnd ℂ) y = y) (a b : PhyslibColdAtoms.Scattering.Level K N) :
  (starRingEnd ℂ) (M.levelRate F φ₁ φ₂ y a b) = M.levelRate F φ₁ φ₂ y b a
```

Hypotheses:

- `hy : (starRingEnd ℂ) y = y`

### `PhyslibColdAtoms.Scattering.FieldModes.norm_levelRate_le`

A bound for all levels, phases, times and places.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.norm_levelRate_le {K : Type} [Fintype K] {N : ℕ}
  [DecidableEq K] (M : PhyslibColdAtoms.Scattering.FieldModes K)
  {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ Q Y : ℝ}
  (hQ : ∀ (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖M.emit n' n‖ ≤ Q) {y : ℂ}
  (hy : ‖y‖ ≤ Y) (a b : PhyslibColdAtoms.Scattering.Level K N) :
  ‖M.levelRate F φ₁ φ₂ y a b‖ ≤ 2 * (F.w₁ + F.w₂) * Y + 2 * Q
```

Hypotheses:

- `hQ : ∀ (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖M.emit n' n‖ ≤ Q`
- `hy : ‖y‖ ≤ Y`

### `PhyslibColdAtoms.Scattering.FieldModes.norm_field_le`

The field of the pulse is bounded.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.norm_field_le {F : PhyslibColdAtoms.Scattering.LightFields}
  {T s₀ : ℝ} {h : PhyslibColdAtoms.Scattering.Space3 → ℝ} {S H : ℝ}
  (hS : ∀ s ∈ Set.Icc 0 T, |F.shape s| ≤ S) (S0 : 0 ≤ S)
  (hh : ∀ (v : PhyslibColdAtoms.Scattering.Space3), |h v| ≤ H) (s : ℝ)
  (v : PhyslibColdAtoms.Scattering.Space3) :
  ‖↑(if s ∈ Set.Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0) * ↑(h v)‖ ≤ S * H
```

Hypotheses:

- `hS : ∀ s ∈ Set.Icc 0 T, |F.shape s| ≤ S`
- `S0 : 0 ≤ S`
- `hh : ∀ (v : PhyslibColdAtoms.Scattering.Space3), |h v| ≤ H`

### `PhyslibColdAtoms.Scattering.FieldModes.levels_oneAtom`

**These are proper lasers.**

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.levels_oneAtom.{u_1} {K : Type} [Fintype K] {N : ℕ}
  [DecidableEq K] (M : PhyslibColdAtoms.Scattering.FieldModes K) {ι : Type u_1}
  {level : ι → PhyslibColdAtoms.Scattering.Level K N} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ T s₀ : ℝ} {h : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {photon : PhyslibColdAtoms.Scattering.Space3}
  {D ω : ℝ} [Fintype ι] {B : ℝ} (hB : 1 ≤ B) (ch : Continuous h)
  (hh : ∀ (v : PhyslibColdAtoms.Scattering.Space3), |h v| ≤ B) :
  ∃ A₀, (M.levels level F φ₁ φ₂ T s₀ h A photon D ω).OneAtom A₀ B
```

Hypotheses:

- `hB : 1 ≤ B`
- `ch : Continuous h`
- `hh : ∀ (v : PhyslibColdAtoms.Scattering.Space3), |h v| ≤ B`

### `PhyslibColdAtoms.Scattering.FieldModes.levels_uniform`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.levels_uniform.{u_1} {K : Type} [Fintype K] {N : ℕ}
  [DecidableEq K] (M : PhyslibColdAtoms.Scattering.FieldModes K) {ι : Type u_1}
  {level : ι → PhyslibColdAtoms.Scattering.Level K N} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ T s₀ : ℝ} {h : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {photon : PhyslibColdAtoms.Scattering.Space3}
  {D ω : ℝ} (uh : UniformContinuous h) (i j : ι) :
  UniformContinuous ((M.levels level F φ₁ φ₂ T s₀ h A photon D ω).profile i j)
```

Hypotheses:

- `uh : UniformContinuous h`

### `PhyslibColdAtoms.Scattering.FieldModes.kinetic₁_levelEnergy`

In each level the atom has the kinetic energy of the same mass.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.kinetic₁_levelEnergy {K : Type} [Fintype K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {photon : PhyslibColdAtoms.Scattering.Space3} {D ω : ℝ}
  (a : PhyslibColdAtoms.Scattering.Level K N) :
  PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ A.c (M.levelEnergy A photon D ω a)
```

## B. The levels of the block `0`

### `PhyslibColdAtoms.Scattering.dressedLevel`

The levels of the states in `LightField`.

```lean
def PhyslibColdAtoms.Scattering.dressedLevel {K : Type} {N : ℕ} {X Γ : Type} (x : X → ℤ) (γ : Γ → ℤ) :
  PhyslibColdAtoms.Scattering.Dressed X Γ K N → PhyslibColdAtoms.Scattering.Level K N
```

Definition:

```lean
def _root_.PhyslibColdAtoms.Scattering.dressedLevel {X Γ : Type} (x : X → ℤ) (γ : Γ → ℤ) : Dressed X Γ K N → Level K N := Sum.elim (fun e => ⟨0, true, x e.1, e.2⟩) fun a => ⟨0, false, γ a.1, a.2.1⟩
```

### `PhyslibColdAtoms.Scattering.FieldModes.levelRate_same`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.levelRate_same {K : Type} [Fintype K] {N : ℕ} [DecidableEq K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} (y : ℂ) {a b : PhyslibColdAtoms.Scattering.Level K N} (h : a.up = b.up) :
  M.levelRate F φ₁ φ₂ y a b = 0
```

Hypotheses:

- `h : a.up = b.up`

### `PhyslibColdAtoms.Scattering.FieldModes.link_apply`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.link_apply {K : Type} [Fintype K] {N : ℕ} [DecidableEq K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ T s₀ : ℝ} {X Γ : Type} {x : X → ℤ} {γ : Γ → ℤ} (s : ℝ) (y : ℂ)
  (hy : y = ↑(if s ∈ Set.Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0)) (z : ℝ)
  (e : X × PhyslibColdAtoms.Scattering.Photons K N) (a : Γ × { n // n ≠ 0 }) :
  PhyslibColdAtoms.Scattering.FieldModes.link x γ M F φ₁ φ₂ T s₀ s e a *
      ↑(if e.2 = ↑a.2 then z else 1) =
    M.levelRate F φ₁ φ₂ (y * ↑z) (PhyslibColdAtoms.Scattering.dressedLevel x γ (Sum.inl e))
      (PhyslibColdAtoms.Scattering.dressedLevel x γ (Sum.inr a))
```

Hypotheses:

- `hy : y = ↑(if s ∈ Set.Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0)`

### `PhyslibColdAtoms.Scattering.FieldModes.around_apply`

**The lasers of `LightField` are those for the levels of the block `0`.**

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.around_apply {K : Type} [Fintype K] {N : ℕ} [DecidableEq K]
  (M : PhyslibColdAtoms.Scattering.FieldModes K) {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ T s₀ : ℝ} {h : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {photon : PhyslibColdAtoms.Scattering.Space3} {D : ℝ}
  {X Γ : Type} {x : X → ℤ} {γ : Γ → ℤ} (i j : PhyslibColdAtoms.Scattering.Dressed X Γ K N) (s : ℝ)
  (v : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.FieldModes.around x γ M F φ₁ φ₂ T s₀ h A photon D).strength i j s *
      (PhyslibColdAtoms.Scattering.FieldModes.around x γ M F φ₁ φ₂ T s₀ h A photon D).profile i j
        v =
    M.levelRate F φ₁ φ₂ (↑(if s ∈ Set.Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0) * ↑(h v))
      (PhyslibColdAtoms.Scattering.dressedLevel x γ i)
      (PhyslibColdAtoms.Scattering.dressedLevel x γ j)
```

### `PhyslibColdAtoms.Scattering.FieldModes.energies_eq`

The same for the energies. The frequency of the light plays no part in the block `0`.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.energies_eq {K : Type} [Fintype K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {photon : PhyslibColdAtoms.Scattering.Space3} {D ω : ℝ} {X Γ : Type} {x : X → ℤ} {γ : Γ → ℤ}
  (i : PhyslibColdAtoms.Scattering.Dressed X Γ K N) (κ : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.FieldModes.energies x γ M A photon D i κ =
    M.levelEnergy A photon D ω (PhyslibColdAtoms.Scattering.dressedLevel x γ i) κ
```

### `PhyslibColdAtoms.Scattering.FieldModes.norm_through_levelRate_le`

**A bound on how fast such lasers change the states** that is the same for all phases, times and places, and for all frequencies of the light.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.norm_through_levelRate_le.{u_1} {K : Type} [Fintype K]
  {N : ℕ} [DecidableEq K] (M : PhyslibColdAtoms.Scattering.FieldModes K) {ι : Type u_1}
  {level : ι → PhyslibColdAtoms.Scattering.Level K N} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} [Fintype ι] {Q Y : ℝ}
  (hQ : ∀ (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖M.emit n' n‖ ≤ Q) {y : ℂ}
  (hy : ‖y‖ ≤ Y) (z : ι → ℂ) :
  ‖PhyslibColdAtoms.Scattering.vec
        (PhyslibColdAtoms.Scattering.through (fun i j => M.levelRate F φ₁ φ₂ y (level i) (level j))
          z)‖ ≤
    ↑(Fintype.card ι) * (2 * (F.w₁ + F.w₂) * Y + 2 * Q) * ‖PhyslibColdAtoms.Scattering.vec z‖
```

Hypotheses:

- `hQ : ∀ (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖M.emit n' n‖ ≤ Q`
- `hy : ‖y‖ ≤ Y`
