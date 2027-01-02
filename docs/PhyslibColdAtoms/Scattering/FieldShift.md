# The quantum field shifts the energy of an atom

Module `PhyslibColdAtoms.Scattering.FieldShift`, source [`PhyslibColdAtoms/Scattering/FieldShift.lean`](../../../PhyslibColdAtoms/Scattering/FieldShift.lean).

## Overview

An atom that flies through the quantum field without beams, in its ground state and without photons, can't emit a real photon. In `FieldWay` a bound on what the field does to it grows with the time of the flight. Here the bound doesn't: all states that the atom can reach lie far above the ground state, so by `LowestState` the field only
shifts the energy of each of its two states by a small number. What grows with the time is a phase, and this phase is known.

## Key results

* `ShiftedWay` : a way on which each of the two states only gets a phase. `SmallShift` : the shifts are at most `z` and have at most the slope `z`.
* `LightAtom.exists_frequency_shift_all` : **from one frequency on, the field only shifts the two energies, up to `z`, for a way of any length.** The shift may differ between the two states.

## Hypotheses

Those of `FieldWay`: an atom with finitely many levels, finitely many modes and at most `N` photons in each. The atom has no photons at the start of the way.

## A. A way that only turns phases

### `PhyslibColdAtoms.Scattering.ShiftedWay`

**On the way from `s₀` to `s₁` each of the two states of the ideal pulses only gets a phase**, up to `z`. The phase grows with the time at the rate `s`, which depends on the state and on the momentum.

```lean
def PhyslibColdAtoms.Scattering.ShiftedWay {ρ : Type} [Fintype ρ] [DecidableEq ρ]
  (F : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) PhyslibColdAtoms.Scattering.Space3)
  (D₁ : Set PhyslibColdAtoms.Scattering.Space3) (s₀ s₁ : ℝ)
  (s : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ) (z : ℝ) : Prop
```

Definition:

```lean
def ShiftedWay {ρ : Type} [Fintype ρ] [DecidableEq ρ] (F : Lasers (Fin 2 ⊕ ρ) Space3) (D₁ : Set Space3) (s₀ s₁ : ℝ) (s : Fin 2 → Space3 → ℝ) (z : ℝ) : Prop :=
  ∀ a, ∃ W, F.Turns (fun _ => 0) s₀ s₁ W ∧ (∀ κ, W s₀ κ = 1) ∧ ∀ κ ∈ D₁, ‖vec fun j => W s₁ κ j (.inl a) - ph (-((s₁ - s₀) * s a κ)) * (Pi.single (.inl a) 1 : Fin 2 ⊕ ρ → ℂ) j‖ ≤ z
```

### `PhyslibColdAtoms.Scattering.SmallShift`

**A field that shifts the two states** at the rates `s`, which are at most `z` and have at most the slope `z`.

```lean
structure PhyslibColdAtoms.Scattering.SmallShift (s : Fin 2 → PhyslibColdAtoms.Scattering.Space3 → ℝ)
  (z : ℝ) : Prop
```

Definition:

```lean
structure SmallShift (s : Fin 2 → Space3 → ℝ) (z : ℝ) : Prop where
  slope : ∀ a κ κ', |s a κ - s a κ'| ≤ z * ‖κ - κ'‖
  size : ∀ a κ, |s a κ| ≤ z
```

## B. The shift of an atom in the quantum field

### `PhyslibColdAtoms.Scattering.LightAtom.block_neg`

**Every other state that the atom can reach on the way has given up photon pairs of the beams**, so it has a lower block.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.block_neg {K : Type} [Fintype K] {N : ℕ} {ρ X Γ J : Type}
  {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N}
  (R : PhyslibColdAtoms.Scattering.Rungs r (PhyslibColdAtoms.Scattering.dressedRung x))
  (out : ∀ (f : J), (level f).block ≠ 0) {a : Fin 2}
  {j : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J} (hj : j ≠ Sum.inl a)
  (h₁ :
    (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j).site₁ =
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level (Sum.inl a)).site₁)
  (h₂ :
    (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j).site₂ =
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level (Sum.inl a)).site₂) :
  (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j).block ≤ -1
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Rungs r (PhyslibColdAtoms.Scattering.dressedRung x)`
- `out : ∀ (f : J), (level f).block ≠ 0`
- `hj : j ≠ Sum.inl a`
- `h₁ : (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j).site₁ = (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level (Sum.inl a)).site₁`
- `h₂ : (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j).site₂ = (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level (Sum.inl a)).site₂`

### `PhyslibColdAtoms.Scattering.LightAtom.wayMatrix`

The couplings on the way, which don't change with the time or the momentum.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.wayMatrix {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {ρ X Γ J : Type} (M : PhyslibColdAtoms.Scattering.FieldModes K) (r : ρ → ℤ) (x : X → ℤ)
  (γ : Γ → ℤ) (level : J → PhyslibColdAtoms.Scattering.Level K N) :
  Matrix (Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J)
    (Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J) ℂ
```

Definition:

```lean
noncomputable def wayMatrix (r : ρ → ℤ) (x : X → ℤ) (γ : Γ → ℤ) (level : J → Level K N) : Matrix (Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) (Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) ℂ :=
  Matrix.of fun i j => M.shake (atomLevel r x γ level j) (atomLevel r x γ level i) + conj (M.shake (atomLevel r x γ level i) (atomLevel r x γ level j))
```

### `PhyslibColdAtoms.Scattering.LightAtom.wayMatrix_hermitian`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.wayMatrix_hermitian {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ}
  {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} :
  (PhyslibColdAtoms.Scattering.LightAtom.wayMatrix M r x γ level).IsHermitian
```

### `PhyslibColdAtoms.Scattering.LightAtom.wayMatrix_sites`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.wayMatrix_sites {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ}
  {level : J → PhyslibColdAtoms.Scattering.Level K N} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  {i j : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J}
  (h : PhyslibColdAtoms.Scattering.LightAtom.wayMatrix M r x γ level i j ≠ 0) :
  (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i).site₁ =
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j).site₁ ∧
    (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i).site₂ =
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j).site₂
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.LightAtom.wayMatrix M r x γ level i j ≠ 0`

### `PhyslibColdAtoms.Scattering.LightAtom.wayMatrix_self`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.wayMatrix_self {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ}
  {level : J → PhyslibColdAtoms.Scattering.Level K N} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  (i : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J) :
  PhyslibColdAtoms.Scattering.LightAtom.wayMatrix M r x γ level i i = 0
```

### `PhyslibColdAtoms.Scattering.LightAtom.norm_wayMatrix_le`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.norm_wayMatrix_le {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ}
  {level : J → PhyslibColdAtoms.Scattering.Level K N} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  {Q : ℝ} (Q0 : 0 ≤ Q) (hQ : ∀ (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖M.emit n n'‖ ≤ Q)
  (i j : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J) :
  ‖PhyslibColdAtoms.Scattering.LightAtom.wayMatrix M r x γ level i j‖ ≤ 2 * Q
```

Hypotheses:

- `Q0 : 0 ≤ Q`
- `hQ : ∀ (n n' : PhyslibColdAtoms.Scattering.Photons K N), ‖M.emit n n'‖ ≤ Q`

### `PhyslibColdAtoms.Scattering.LightAtom.exists_frequency_shift_all`

**On the way the quantum field only shifts the energy of the atom, for as long as we like.** From one frequency on, for all light within `q` with the detuning `D`, the shift and its slope are at most `z`, and so is what else happens to the atom. The frequency doesn't depend on the time `s₁ - s₀` that the way takes.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.exists_frequency_shift_all {K : Type} [Fintype K]
  [DecidableEq K] {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ}
  {x : X → ℤ} {γ : Γ → ℤ} [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J]
  [DecidableEq (ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J)] (D q : ℝ)
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {R z : ℝ} (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R)
  (level : J → PhyslibColdAtoms.Scattering.Level K N) (out : ∀ (f : J), (level f).block ≠ 0)
  (hz : 0 < z) :
  ∃ ω₀,
    ∀ {M : PhyslibColdAtoms.Scattering.FieldModes K} {photon : PhyslibColdAtoms.Scattering.Space3}
      {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)},
      ℓ.InField M γ photon →
        ℓ.mirror.D = D →
          M.Within photon q →
            ∀ ω ≥ ω₀,
              ∃ s,
                PhyslibColdAtoms.Scattering.SmallShift s z ∧
                  ∀ (s₀ s₁ : ℝ),
                    s₀ ≤ s₁ →
                      PhyslibColdAtoms.Scattering.ShiftedWay
                        (PhyslibColdAtoms.Scattering.LightAtom.onTheWay γ level ℓ M ω s₀ s₁) D₁ s₀
                        s₁ s z
```

Hypotheses:

- `hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R`
- `out : ∀ (f : J), (level f).block ≠ 0`
- `hz : 0 < z`
