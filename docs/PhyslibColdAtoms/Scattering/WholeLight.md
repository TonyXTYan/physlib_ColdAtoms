# A two-level atom in the whole light of two beams

Module `PhyslibColdAtoms.Scattering.WholeLight`, source [`PhyslibColdAtoms/Scattering/WholeLight.lean`](../../../PhyslibColdAtoms/Scattering/WholeLight.lean).

## Overview

The electric field of two beams, `w₁ cos(k₁x - ω₁s + φ₁) + w₂ cos(k₂x - ω₂s + φ₂)`, takes an atom from its ground state to its excited state or back. In each step the atom takes up a photon of one of the beams, or gives one to it. So a state of the atom is given by the numbers `(n₁, n₂)` of the photons that it has taken up,
by its inner state, and by the photons that it has emitted into other modes. In the frame that turns with these numbers the couplings are at rest, for all of the four steps. The two steps in which the atom goes up with a photon that it takes up, or down with one that it gives away, are near the
resonance. The other two are off by the sum of the frequencies.

## Key results

* `Level` : a state of the atom, with the numbers of photons `Level.site₁` and `Level.site₂`.
* `LightFields.dip` : **the coupling of the electric field of the beams between any two levels.**
* `FieldModes.blocks` : the levels that the atom reaches only over the steps far from the resonance.
* `wholeCounter` : these steps for all levels.

## Hypotheses

A finite number of levels, any that one likes. The emission of photons into other modes is taken near the resonance only, as in `LightField`.

## A. The levels

### `PhyslibColdAtoms.Scattering.Level`

**A state of a two-level atom in two beams of light**: `up` tells whether it is excited, `photons` which photons it has emitted into other modes, and `rung` how much of the momentum difference of the beams it has. The levels in the block `0` are those that the atom reaches near the resonance. In each
further block it has taken two more photons from the beams than in the one before.

```lean
structure PhyslibColdAtoms.Scattering.Level (K : Type) (N : ℕ) : Type
```

Definition:

```lean
@[ext] structure Level (K : Type) (N : ℕ) where
  block : ℤ
  up : Bool
  rung : ℤ
  photons : Photons K N
```

### `PhyslibColdAtoms.Scattering.Level.ext`

```lean
theorem PhyslibColdAtoms.Scattering.Level.ext {K : Type} {N : ℕ}
  {x y : PhyslibColdAtoms.Scattering.Level K N} (block : x.block = y.block) (up : x.up = y.up)
  (rung : x.rung = y.rung) (photons : x.photons = y.photons) : x = y
```

Hypotheses:

- `block : x.block = y.block`
- `up : x.up = y.up`
- `rung : x.rung = y.rung`
- `photons : x.photons = y.photons`

### `PhyslibColdAtoms.Scattering.Level.ext_iff`

```lean
theorem PhyslibColdAtoms.Scattering.Level.ext_iff {K : Type} {N : ℕ}
  {x y : PhyslibColdAtoms.Scattering.Level K N} :
  x = y ↔ x.block = y.block ∧ x.up = y.up ∧ x.rung = y.rung ∧ x.photons = y.photons
```

### `PhyslibColdAtoms.Scattering.Level.emitted`

How many photons the atom has emitted into other modes.

```lean
def PhyslibColdAtoms.Scattering.Level.emitted {K : Type} [Fintype K] {N : ℕ}
  (a : PhyslibColdAtoms.Scattering.Level K N) : ℤ
```

Definition:

```lean
def emitted (a : Level K N) : ℤ := ∑ k, ((a.photons k : ℕ) : ℤ)
```

### `PhyslibColdAtoms.Scattering.Level.site₁`

**How many photons the atom has taken from the first beam**, less those that it gave to it.

```lean
def PhyslibColdAtoms.Scattering.Level.site₁ {K : Type} [Fintype K] {N : ℕ}
  (a : PhyslibColdAtoms.Scattering.Level K N) : ℤ
```

Definition:

```lean
def site₁ (a : Level K N) : ℤ := a.rung + a.emitted + 2 * a.block + if a.up then 1 else 0
```

### `PhyslibColdAtoms.Scattering.Level.site₂`

**How many photons the atom has taken from the second beam**, less those that it gave to it.

```lean
def PhyslibColdAtoms.Scattering.Level.site₂ {K : Type} {N : ℕ}
  (a : PhyslibColdAtoms.Scattering.Level K N) : ℤ
```

Definition:

```lean
def site₂ (a : Level K N) : ℤ := -a.rung
```

### `PhyslibColdAtoms.Scattering.Level.ext_site`

These numbers, the inner state and the emitted photons give the level.

```lean
theorem PhyslibColdAtoms.Scattering.Level.ext_site {K : Type} [Fintype K] {N : ℕ}
  {a b : PhyslibColdAtoms.Scattering.Level K N} (h₁ : a.site₁ = b.site₁) (h₂ : a.site₂ = b.site₂)
  (hu : a.up = b.up) (hp : a.photons = b.photons) : a = b
```

Hypotheses:

- `h₁ : a.site₁ = b.site₁`
- `h₂ : a.site₂ = b.site₂`
- `hu : a.up = b.up`
- `hp : a.photons = b.photons`

### `PhyslibColdAtoms.Scattering.LightFields.dip`

**The electric field of the beams takes the atom from the level `a` to the level `b`** in one step: the atom changes its inner state and takes up one photon, from the first beam or from the second one. The step back gives the photon away. The phase of the first beam is counted as in `LightFields.amp`.

```lean
def PhyslibColdAtoms.Scattering.LightFields.dip {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  (a b : PhyslibColdAtoms.Scattering.Level K N) : ℂ
```

Definition:

```lean
noncomputable def LightFields.dip (F : LightFields) (φ₁ φ₂ : ℝ) (a b : Level K N) : ℂ :=
  if a.up ≠ b.up ∧ a.photons = b.photons then
    if b.site₁ = a.site₁ + 1 ∧ b.site₂ = a.site₂ then F.w₁ * (F.sgn * ph φ₁) else if b.site₁ = a.site₁ ∧ b.site₂ = a.site₂ + 1 then F.w₂ * ph φ₂ else 0
  else 0
```

### `PhyslibColdAtoms.Scattering.LightFields.against`

**The step far from the resonance**: the atom goes down and takes up a photon.

```lean
def PhyslibColdAtoms.Scattering.LightFields.against {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  (a b : PhyslibColdAtoms.Scattering.Level K N) : ℂ
```

Definition:

```lean
noncomputable def LightFields.against (F : LightFields) (φ₁ φ₂ : ℝ) (a b : Level K N) : ℂ := if a.up then F.dip φ₁ φ₂ a b else 0
```

### `PhyslibColdAtoms.Scattering.dip_ne_zero`

```lean
theorem PhyslibColdAtoms.Scattering.dip_ne_zero {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  {a b : PhyslibColdAtoms.Scattering.Level K N} (h : F.dip φ₁ φ₂ a b ≠ 0) :
  a.up ≠ b.up ∧
    a.photons = b.photons ∧
      (b.site₁ = a.site₁ + 1 ∧ b.site₂ = a.site₂ ∨ b.site₁ = a.site₁ ∧ b.site₂ = a.site₂ + 1)
```

Hypotheses:

- `h : F.dip φ₁ φ₂ a b ≠ 0`

### `PhyslibColdAtoms.Scattering.against_ne_zero`

**This step leads to the next block.**

```lean
theorem PhyslibColdAtoms.Scattering.against_ne_zero {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  {a b : PhyslibColdAtoms.Scattering.Level K N} (h : F.against φ₁ φ₂ a b ≠ 0) :
  a.up = true ∧
    b.up = false ∧
      b.block = a.block + 1 ∧ b.photons = a.photons ∧ (b.rung = a.rung ∨ b.rung = a.rung - 1)
```

Hypotheses:

- `h : F.against φ₁ φ₂ a b ≠ 0`

### `PhyslibColdAtoms.Scattering.norm_dip_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_dip_le {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  (a b : PhyslibColdAtoms.Scattering.Level K N) :
  ‖F.dip φ₁ φ₂ a b‖ ≤
    (if a.up ≠ b.up ∧ a.photons = b.photons ∧ b.site₁ = a.site₁ + 1 ∧ b.site₂ = a.site₂ then F.w₁
      else 0) +
      if a.up ≠ b.up ∧ a.photons = b.photons ∧ b.site₁ = a.site₁ ∧ b.site₂ = a.site₂ + 1 then F.w₂
      else 0
```

## B. The couplings of all states

### `PhyslibColdAtoms.Scattering.counter`

**All steps far from the resonance**, between the states with the levels `level`.

```lean
def PhyslibColdAtoms.Scattering.counter.{u_1} {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) {ι : Type u_1}
  (level : ι → PhyslibColdAtoms.Scattering.Level K N) (i j : ι) : ℂ
```

Definition:

```lean
noncomputable def counter (i j : ι) : ℂ := F.against φ₁ φ₂ (level j) (level i) + conj (F.against φ₁ φ₂ (level i) (level j))
```

### `PhyslibColdAtoms.Scattering.counter_symm`

```lean
theorem PhyslibColdAtoms.Scattering.counter_symm.{u_1} {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) {ι : Type u_1}
  (level : ι → PhyslibColdAtoms.Scattering.Level K N) (i j : ι) :
  (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.counter F φ₁ φ₂ level i j) =
    PhyslibColdAtoms.Scattering.counter F φ₁ φ₂ level j i
```

### `PhyslibColdAtoms.Scattering.counter_ne_zero`

Such a step joins the excited state and the ground state in the next block.

```lean
theorem PhyslibColdAtoms.Scattering.counter_ne_zero.{u_1} {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) {ι : Type u_1}
  (level : ι → PhyslibColdAtoms.Scattering.Level K N) {i j : ι}
  (h : PhyslibColdAtoms.Scattering.counter F φ₁ φ₂ level i j ≠ 0) :
  F.against φ₁ φ₂ (level j) (level i) ≠ 0 ∨ F.against φ₁ φ₂ (level i) (level j) ≠ 0
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.counter F φ₁ φ₂ level i j ≠ 0`

### `PhyslibColdAtoms.Scattering.sum_counter_le`

**Each state has at most one such step for each beam.**

```lean
theorem PhyslibColdAtoms.Scattering.sum_counter_le.{u_1} {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) {ι : Type u_1}
  (level : ι → PhyslibColdAtoms.Scattering.Level K N) [Fintype ι] (inj : Function.Injective level)
  (i : ι) : ∑ j, ‖PhyslibColdAtoms.Scattering.counter F φ₁ φ₂ level i j‖ ≤ F.w₁ + F.w₂
```

Hypotheses:

- `inj : Function.Injective level`

## C. The energies

### `PhyslibColdAtoms.Scattering.FieldModes.levelEnergy`

**The energy of a level over `ħ`**, in the frame that turns with the beams: the kinetic energy with the momentum of all photons, the energy of the excited state, and the photons themselves. `ω` is the frequency of the first beam, and `D` how far it is above the resonance, with `D < 0` below it.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.levelEnergy {K : Type} [Fintype K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (photon : PhyslibColdAtoms.Scattering.Space3) (D ω : ℝ)
  (a : PhyslibColdAtoms.Scattering.Level K N) (κ : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def levelEnergy (A : FlyingAtom) (photon : Space3) (D ω : ℝ) (a : Level K N) (κ : Space3) : ℝ :=
  A.c * ‖κ + A.p + (a.rung : ℝ) • (A.p' - A.p) + (if a.up then photon else 0) + M.recoiled photon a.photons + (2 * a.block : ℝ) • photon‖ ^ 2 - a.rung * A.freq - (if a.up then D else 0) + M.photonEnergy D a.photons - 2 * a.block * ω
```

### `PhyslibColdAtoms.Scattering.FieldModes.levelEnergy_eq`

**The same with the numbers of photons**: `k₁ = photon` and `k₂ = photon - (p' - p)` are the momenta of a photon of each beam, `ω` and `ω - freq` their frequencies, and the atom has the frequency `ω - D`.

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.levelEnergy_eq {K : Type} [Fintype K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (photon : PhyslibColdAtoms.Scattering.Space3) (D ω : ℝ)
  (a : PhyslibColdAtoms.Scattering.Level K N) (κ : PhyslibColdAtoms.Scattering.Space3) :
  M.levelEnergy A photon D ω a κ =
    (A.c *
              ‖κ + A.p + ↑a.site₁ • photon + ↑a.site₂ • (photon - (A.p' - A.p)) -
                    ∑ k, ↑↑(a.photons k) • M.momentum k‖ ^
                2 +
            if a.up = true then ω - D else 0) -
          ↑a.site₁ * ω -
        ↑a.site₂ * (ω - A.freq) +
      ∑ k, ↑↑(a.photons k) * (ω - D + M.offset k)
```

### `PhyslibColdAtoms.Scattering.FieldModes.gap_of_against`

**The states of a step far from the resonance are about `2ω` apart.**

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.gap_of_against {K : Type} [Fintype K] {N : ℕ}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ)
  (M : PhyslibColdAtoms.Scattering.FieldModes K) {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {photon : PhyslibColdAtoms.Scattering.Space3} {D ω : ℝ}
  {a b : PhyslibColdAtoms.Scattering.Level K N} {κ : PhyslibColdAtoms.Scattering.Space3}
  (h : F.against φ₁ φ₂ a b ≠ 0) {k : ℝ} (ha : |M.levelEnergy A photon D 0 a κ| ≤ k)
  (hb : |M.levelEnergy A photon D 0 b κ| ≤ k) :
  2 * ω - 2 * k ≤ |M.levelEnergy A photon D ω a κ - M.levelEnergy A photon D ω b κ|
```

Hypotheses:

- `h : F.against φ₁ φ₂ a b ≠ 0`
- `ha : |M.levelEnergy A photon D 0 a κ| ≤ k`
- `hb : |M.levelEnergy A photon D 0 b κ| ≤ k`
