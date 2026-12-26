# Virtual photons

Module `PhyslibColdAtoms.Scattering.Virtual`, source [`PhyslibColdAtoms/Scattering/Virtual.lean`](../../../PhyslibColdAtoms/Scattering/Virtual.lean).

## Overview

An atom also couples to the modes of the light field in ways that don't keep the energy: it goes up and emits a photon, or goes down and takes one up. The rotating-wave approximation leaves these steps out. They go on without the beams too. This file adds them for the whole times that the lasers of the two pulses are taken for.
In the frame of `WholeLight` they join states of neighbouring blocks, about twice the frequency of the light apart, so `FarCouplings` bounds them too.

## Key results

* `AtomLasers.always` : lasers with further couplings that act all the time that the lasers are taken for, `AtomLasers.Ideal.always` : **they stay near ideal**.
* `FieldModes.rise` : the atom goes up and emits a photon. `FieldModes.shake_eq` : with `FieldModes.fall` this is the whole coupling to the electric field of the modes.

## Hypotheses

A finite number of states and modes. The couplings act during the times that the lasers of the two pulses are taken for, `[0, σ]` and `[ρ₀, ρ']`, and not on the flight between them.

## A. Couplings that act all the time

### `PhyslibColdAtoms.Scattering.AtomLasers.always`

**Lasers with further couplings `C` that act all the time**: during the times `[0, σ]` of the mirror pulse, and during the times `[ρ₀, ρ']` of the splitting pulse, also while the beams are off. On the flight between these times nothing acts.

```lean
def PhyslibColdAtoms.Scattering.AtomLasers.always {ρ : Type} [Fintype ρ]
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {B : ℝ}
  (k : PhyslibColdAtoms.Scattering.AtomLasers A ρ Unit B) (C : Fin 2 ⊕ ρ → Fin 2 ⊕ ρ → ℂ)
  (σ ρ₀ ρ' : ℝ) (hB : 1 ≤ B) (hM : (k.mirror ()).Apart C) (hS : ∀ (φ : ℝ), (k.split () φ).Apart C) :
  PhyslibColdAtoms.Scattering.AtomLasers A ρ Unit B
```

Definition:

```lean
noncomputable def AtomLasers.always (k : AtomLasers A ρ Unit B) (C : Fin 2 ⊕ ρ → Fin 2 ⊕ ρ → ℂ) (σ ρ₀ ρ' : ℝ) (hB : 1 ≤ B) (hM : (k.mirror ()).Apart C) (hS : ∀ φ, (k.split () φ).Apart C) : AtomLasers A ρ Unit B where
  energy := k.energy
  continuous_energy := k.continuous_energy
  energy_two := k.energy_two
  mirror _ := (k.mirror ()).withFar C (fun _ => 1) 0 σ fun _ => 1
  split _ φ := (k.split () φ).withFar C (fun _ => 1) ρ₀ (ρ' - ρ₀) fun _ => 1
  mirror_energy _ := k.mirror_energy ()
  split_energy _ φ := k.split_energy () φ
  one _ φ := by
    obtain ⟨M, h₁, h₂⟩ := k.one () φ
    obtain ⟨M₁, q₁⟩ := hM.oneAtom (p := fun _ => 1) (s₀ := 0) (T := σ) (h := fun _ => 1) h₁ continuous_const continuous_const fun v => by simpa using hB
    obtain ⟨M₂, q₂⟩ := (hS φ).oneAtom (p := fun _ => 1) (s₀ := ρ₀) (T := ρ' - ρ₀) (h := fun _ => 1) h₂ continuous_const continuous_const fun v => by simpa using hB
    exact ⟨max M₁ M₂, q₁.mono (le_max_left _ _) le_rfl, q₂.mono (le_max_right _ _) le_rfl⟩
  turn := k.turn
  norm_turn := k.norm_turn
```

### `PhyslibColdAtoms.Scattering.AtomLasers.uniform_always`

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.uniform_always {ρ : Type} [Fintype ρ]
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {B : ℝ}
  {k : PhyslibColdAtoms.Scattering.AtomLasers A ρ Unit B} {C : Fin 2 ⊕ ρ → Fin 2 ⊕ ρ → ℂ}
  {σ ρ₀ ρ' : ℝ} {hB : 1 ≤ B} {hM : (k.mirror ()).Apart C} {hS : ∀ (φ : ℝ), (k.split () φ).Apart C}
  (u : k.Uniform ()) : (k.always C σ ρ₀ ρ' hB hM hS).Uniform ()
```

Hypotheses:

- `hB : 1 ≤ B`
- `hM : (k.mirror ()).Apart C`
- `hS : ∀ (φ : ℝ), (k.split () φ).Apart C`
- `u : k.Uniform ()`

### `PhyslibColdAtoms.Scattering.AtomLasers.Shaken`

**What the bounds need of such couplings**: `v` bounds the sum of the couplings of each state, `G` the differences of the energies of the states that they join, and `a` how fast the lasers can change the states at any time and place.

```lean
structure PhyslibColdAtoms.Scattering.AtomLasers.Shaken {ρ : Type} [Fintype ρ]
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {B : ℝ}
  (k : PhyslibColdAtoms.Scattering.AtomLasers A ρ Unit B) (C : Fin 2 ⊕ ρ → Fin 2 ⊕ ρ → ℂ)
  (D₁ : Set PhyslibColdAtoms.Scattering.Space3) (a v G : ℝ) : Prop
```

Definition:

```lean
structure AtomLasers.Shaken (k : AtomLasers A ρ Unit B) (C : Fin 2 ⊕ ρ → Fin 2 ⊕ ρ → ℂ) (D₁ : Set Space3) (a v G : ℝ) : Prop where
  v_nonneg : 0 ≤ v
  row : ∀ i, ∑ j, ‖C i j‖ ≤ v
  a_nonneg : 0 ≤ a
  G_pos : 0 < G
  gap : ∀ κ ∈ D₁, ∀ i j, C i j ≠ 0 → G ≤ |k.energy i κ - k.energy j κ|
  mirror_rate : ∀ (u : Space3 → Space3) s κ x, ‖(k.mirror ()).turnRate u s κ x‖ ≤ a * ‖x‖
  split_rate : ∀ φ (u : Space3 → Space3) s κ x, ‖(k.split () φ).turnRate u s κ x‖ ≤ a * ‖x‖
```

### `PhyslibColdAtoms.Scattering.AtomLasers.Ideal.always`

**The lasers stay near ideal** with such couplings.

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.Ideal.always {ρ : Type} [Fintype ρ]
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {B : ℝ}
  {k : PhyslibColdAtoms.Scattering.AtomLasers A ρ Unit B} {C : Fin 2 ⊕ ρ → Fin 2 ⊕ ρ → ℂ}
  {σ ρ₀ ρ' : ℝ} {hB : 1 ≤ B} {hM : (k.mirror ()).Apart C} {hS : ∀ (φ : ℝ), (k.split () φ).Apart C}
  [DecidableEq ρ] {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {z w a v G : ℝ}
  (h : k.Ideal D₁ σ ρ₀ ρ' z w) (hσ : 0 ≤ σ) (hρ : ρ₀ ≤ ρ') (H : k.Shaken C D₁ a v G) :
  (k.always C σ ρ₀ ρ' hB hM hS).Ideal D₁ σ ρ₀ ρ' (z + PhyslibColdAtoms.Scattering.farOff a v 0 G σ)
    (w + PhyslibColdAtoms.Scattering.farOff a v 0 G (ρ' - ρ₀))
```

Hypotheses:

- `hB : 1 ≤ B`
- `hM : (k.mirror ()).Apart C`
- `hS : ∀ (φ : ℝ), (k.split () φ).Apart C`
- `h : k.Ideal D₁ σ ρ₀ ρ' z w`
- `hσ : 0 ≤ σ`
- `hρ : ρ₀ ≤ ρ'`
- `H : k.Shaken C D₁ a v G`

### `PhyslibColdAtoms.Scattering.Lasers.norm_turnRate_le`

Lasers with bounded rates between any two states.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.norm_turnRate_le.{u_1, u_2} {ι : Type u_1} {S : Type u_2}
  [Fintype ι] {L : PhyslibColdAtoms.Scattering.Lasers ι S} {q : ℝ} (q0 : 0 ≤ q)
  (h : ∀ (i j : ι) (s : ℝ) (v : S), ‖L.strength i j s * L.profile i j v‖ ≤ q) (u : S → S) (s : ℝ)
  (κ : S) (x : EuclideanSpace ℂ ι) : ‖L.turnRate u s κ x‖ ≤ ↑(Fintype.card ι) * q * ‖x‖
```

Hypotheses:

- `q0 : 0 ≤ q`
- `h : ∀ (i j : ι) (s : ℝ) (v : S), ‖L.strength i j s * L.profile i j v‖ ≤ q`

## B. Up with a photon

### `PhyslibColdAtoms.Scattering.FieldModes.shake`

**The coupling of the atom to the electric field of the modes**, for a step that emits a photon: the atom changes its inner state, and the beams keep their photons.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.shake {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (a b : PhyslibColdAtoms.Scattering.Level K N) : ℂ
```

Definition:

```lean
noncomputable def shake (a b : Level K N) : ℂ := if a.up ≠ b.up ∧ b.site₁ = a.site₁ ∧ b.site₂ = a.site₂ then M.emit b.photons a.photons else 0
```

### `PhyslibColdAtoms.Scattering.FieldModes.rise`

**The atom goes up and emits a photon.**

```lean
def PhyslibColdAtoms.Scattering.FieldModes.rise {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (a b : PhyslibColdAtoms.Scattering.Level K N) : ℂ
```

Definition:

```lean
noncomputable def rise (a b : Level K N) : ℂ := if a.up then 0 else M.shake a b
```

### `PhyslibColdAtoms.Scattering.FieldModes.emitted_of_emit`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.emitted_of_emit {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} (M : PhyslibColdAtoms.Scattering.FieldModes K)
  {a b : PhyslibColdAtoms.Scattering.Level K N} (h : M.emit b.photons a.photons ≠ 0) :
  b.emitted = a.emitted + 1
```

Hypotheses:

- `h : M.emit b.photons a.photons ≠ 0`

### `PhyslibColdAtoms.Scattering.FieldModes.shake_eq`

**Both kinds of steps together.**

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.shake_eq {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (a b : PhyslibColdAtoms.Scattering.Level K N) :
  M.shake a b = M.fall a b + M.rise a b
```

### `PhyslibColdAtoms.Scattering.FieldModes.rise_ne_zero`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.rise_ne_zero {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) {a b : PhyslibColdAtoms.Scattering.Level K N}
  (h : M.rise a b ≠ 0) :
  a.up = false ∧ b.up = true ∧ a.block = b.block + 1 ∧ b.rung = a.rung ∧ b.photons ≠ a.photons
```

Hypotheses:

- `h : M.rise a b ≠ 0`

### `PhyslibColdAtoms.Scattering.FieldModes.norm_rise_le`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.norm_rise_le {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) {Q : ℝ}
  (hQ : ∀ (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖M.emit n' n‖ ≤ Q)
  (a b : PhyslibColdAtoms.Scattering.Level K N) : ‖M.rise a b‖ ≤ Q
```

Hypotheses:

- `hQ : ∀ (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖M.emit n' n‖ ≤ Q`

### `PhyslibColdAtoms.Scattering.FieldModes.virtual`

**All these steps** between the states with the levels `level`.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.virtual.{u_1} {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) {ι : Type u_1}
  (level : ι → PhyslibColdAtoms.Scattering.Level K N) (i j : ι) : ℂ
```

Definition:

```lean
noncomputable def virtual {ι : Type*} (level : ι → Level K N) (i j : ι) : ℂ := M.rise (level j) (level i) + conj (M.rise (level i) (level j))
```

### `PhyslibColdAtoms.Scattering.FieldModes.virtual_symm`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.virtual_symm.{u_1} {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} (M : PhyslibColdAtoms.Scattering.FieldModes K) {ι : Type u_1}
  {level : ι → PhyslibColdAtoms.Scattering.Level K N} (i j : ι) :
  (starRingEnd ℂ) (M.virtual level i j) = M.virtual level j i
```

### `PhyslibColdAtoms.Scattering.FieldModes.virtual_ne_zero`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.virtual_ne_zero.{u_1} {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} (M : PhyslibColdAtoms.Scattering.FieldModes K) {ι : Type u_1}
  {level : ι → PhyslibColdAtoms.Scattering.Level K N} {i j : ι} (h : M.virtual level i j ≠ 0) :
  M.rise (level j) (level i) ≠ 0 ∨ M.rise (level i) (level j) ≠ 0
```

Hypotheses:

- `h : M.virtual level i j ≠ 0`

### `PhyslibColdAtoms.Scattering.FieldModes.sum_virtual_le`

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.sum_virtual_le.{u_1} {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} (M : PhyslibColdAtoms.Scattering.FieldModes K) {ι : Type u_1}
  {level : ι → PhyslibColdAtoms.Scattering.Level K N} [Fintype ι] {Q : ℝ}
  (hQ : ∀ (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖M.emit n' n‖ ≤ Q) (i : ι) :
  ∑ j, ‖M.virtual level i j‖ ≤ ↑(Fintype.card ι) * (2 * Q)
```

Hypotheses:

- `hQ : ∀ (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖M.emit n' n‖ ≤ Q`

### `PhyslibColdAtoms.Scattering.FieldModes.gap_of_block`

**States in neighbouring blocks are about `2ω` apart.**

```lean
theorem PhyslibColdAtoms.Scattering.FieldModes.gap_of_block {K : Type} [Fintype K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {photon : PhyslibColdAtoms.Scattering.Space3} {D ω : ℝ}
  {a b : PhyslibColdAtoms.Scattering.Level K N} {κ : PhyslibColdAtoms.Scattering.Space3}
  (h : b.block = a.block + 1) {k : ℝ} (ha : |M.levelEnergy A photon D 0 a κ| ≤ k)
  (hb : |M.levelEnergy A photon D 0 b κ| ≤ k) :
  2 * ω - 2 * k ≤ |M.levelEnergy A photon D ω a κ - M.levelEnergy A photon D ω b κ|
```

Hypotheses:

- `h : b.block = a.block + 1`
- `ha : |M.levelEnergy A photon D 0 a κ| ≤ k`
- `hb : |M.levelEnergy A photon D 0 b κ| ≤ k`
