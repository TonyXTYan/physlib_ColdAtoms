# Occupation numbers label the states of identical bosons

Module `PhyslibColdAtoms.BoseGas.ManyBosons`, source [`PhyslibColdAtoms/BoseGas/ManyBosons.lean`](../../../PhyslibColdAtoms/BoseGas/ManyBosons.lean).

## Overview

`N` atoms, each in one of the levels `ι`. A state is an amplitude `c f` for every way
`f : Fin N → ι` of putting atom `k` in level `f k`. For identical bosons the amplitude does not change
when the atoms are relabelled: `c (f ∘ σ) = c f`.

Such an amplitude depends only on how many atoms sit in each level, and any function of these
occupation numbers is allowed. So there is one independent state for each set of occupation numbers
`n : ι →₀ ℕ` with `∑ nᵢ = N`, and not one for each way of distributing labelled atoms. This is what
makes the sums over states in `PhyslibColdAtoms.BoseGas.GrandCanonical` run over occupation numbers.

## Key results

* `occupation_eq_iff` : two arrangements have the same occupation numbers exactly when they differ by
  a relabelling of the atoms.
* `symmetricStates`, `byOccupation` : the symmetric amplitudes are the functions of `n`.
* `sum_energy_eq`, `byOccupation_energy` : without interactions the energy is `∑ nᵢ εᵢ`, and it acts
  on these functions by multiplication.

### `PhyslibColdAtoms.totalNumber`

Number of atoms in the state with occupation numbers `n`.

```lean
def PhyslibColdAtoms.totalNumber.{u_1} {ι : Type u_1} (n : ι →₀ ℕ) : ℕ
```

Definition:

```lean
def totalNumber (n : ι →₀ ℕ) : ℕ := n.sum fun _ k => k
```

### `PhyslibColdAtoms.totalNumber_add`

```lean
theorem PhyslibColdAtoms.totalNumber_add.{u_1} {ι : Type u_1} (n p : ι →₀ ℕ) :
  PhyslibColdAtoms.totalNumber (n + p) =
    PhyslibColdAtoms.totalNumber n + PhyslibColdAtoms.totalNumber p
```

### `PhyslibColdAtoms.totalNumber_single`

```lean
theorem PhyslibColdAtoms.totalNumber_single.{u_1} {ι : Type u_1} (i : ι) (k : ℕ) :
  PhyslibColdAtoms.totalNumber (Finsupp.single i k) = k
```

### `PhyslibColdAtoms.occupationOf`

How many atoms the arrangement `f` puts in each level.

```lean
def PhyslibColdAtoms.occupationOf.{u_1} {ι : Type u_1} {N : ℕ} (f : Fin N → ι) : ι →₀ ℕ
```

Definition:

```lean
noncomputable def occupationOf (f : Fin N → ι) : ι →₀ ℕ := ∑ k, Finsupp.single (f k) 1
```

### `PhyslibColdAtoms.occupationOf_apply`

```lean
theorem PhyslibColdAtoms.occupationOf_apply.{u_1} {ι : Type u_1} {N : ℕ} (f : Fin N → ι) (i : ι) :
  (PhyslibColdAtoms.occupationOf f) i = Nat.card { k // f k = i }
```

### `PhyslibColdAtoms.totalNumber_occupationOf`

```lean
theorem PhyslibColdAtoms.totalNumber_occupationOf.{u_1} {ι : Type u_1} {N : ℕ} (f : Fin N → ι) :
  PhyslibColdAtoms.totalNumber (PhyslibColdAtoms.occupationOf f) = N
```

### `PhyslibColdAtoms.occupation_eq_iff`

**Same occupation numbers, same arrangement up to relabelling the atoms.**

```lean
theorem PhyslibColdAtoms.occupation_eq_iff.{u_1} {ι : Type u_1} {N : ℕ} (f g : Fin N → ι) :
  PhyslibColdAtoms.occupationOf f = PhyslibColdAtoms.occupationOf g ↔ ∃ σ, g ∘ ⇑σ = f
```

### `PhyslibColdAtoms.exists_occupationOf_eq`

Every set of occupation numbers comes from an arrangement.

```lean
theorem PhyslibColdAtoms.exists_occupationOf_eq.{u_1} {ι : Type u_1} (N : ℕ) (n : ι →₀ ℕ) :
  PhyslibColdAtoms.totalNumber n = N → ∃ f, PhyslibColdAtoms.occupationOf f = n
```

Hypotheses:

- `PhyslibColdAtoms.totalNumber n = N`

### `PhyslibColdAtoms.symmetricStates`

States of `N` identical bosons: amplitudes that do not change when the atoms are relabelled.

```lean
def PhyslibColdAtoms.symmetricStates.{u_1} (ι : Type u_1) (N : ℕ) : Submodule ℂ ((Fin N → ι) → ℂ)
```

Definition:

```lean
def symmetricStates : Submodule ℂ ((Fin N → ι) → ℂ) where
  carrier := {c | ∀ (σ : Equiv.Perm (Fin N)) (f : Fin N → ι), c (f ∘ σ) = c f}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb σ f => by simp only [Pi.add_apply, ha σ f, hb σ f]
  smul_mem' := fun r c hc σ f => by simp only [Pi.smul_apply, hc σ f]
```

### `PhyslibColdAtoms.apply_eq_of_occupation_eq`

The amplitude depends only on the occupation numbers.

```lean
theorem PhyslibColdAtoms.apply_eq_of_occupation_eq.{u_1} {ι : Type u_1} {N : ℕ}
  (c : ↥(PhyslibColdAtoms.symmetricStates ι N)) {f g : Fin N → ι}
  (h : PhyslibColdAtoms.occupationOf f = PhyslibColdAtoms.occupationOf g) : ↑c f = ↑c g
```

Hypotheses:

- `h : PhyslibColdAtoms.occupationOf f = PhyslibColdAtoms.occupationOf g`

### `PhyslibColdAtoms.arrange`

An arrangement with given occupation numbers.

```lean
def PhyslibColdAtoms.arrange.{u_1} {ι : Type u_1} {N : ℕ}
  (n : { n // PhyslibColdAtoms.totalNumber n = N }) : Fin N → ι
```

Definition:

```lean
noncomputable def arrange (n : {n : ι →₀ ℕ // totalNumber n = N}) : Fin N → ι :=
  (exists_occupationOf_eq N n.1 n.2).choose
```

### `PhyslibColdAtoms.occupationOf_arrange`

```lean
theorem PhyslibColdAtoms.occupationOf_arrange.{u_1} {ι : Type u_1} {N : ℕ}
  (n : { n // PhyslibColdAtoms.totalNumber n = N }) :
  PhyslibColdAtoms.occupationOf (PhyslibColdAtoms.arrange n) = ↑n
```

### `PhyslibColdAtoms.byOccupation`

**One state for each set of occupation numbers.** The symmetric amplitudes of `N` atoms are
exactly the functions of the occupation numbers `n` with `∑ nᵢ = N`.

```lean
def PhyslibColdAtoms.byOccupation.{u_1} (ι : Type u_1) (N : ℕ) :
  ↥(PhyslibColdAtoms.symmetricStates ι N) ≃ₗ[ℂ] { n // PhyslibColdAtoms.totalNumber n = N } → ℂ
```

Definition:

```lean
noncomputable def byOccupation :
    symmetricStates ι N ≃ₗ[ℂ] ({n : ι →₀ ℕ // totalNumber n = N} → ℂ) where
  toFun c n := c.1 (arrange n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun a := ⟨fun f => a ⟨occupationOf f, totalNumber_occupationOf f⟩, fun σ f => by
    exact congrArg a (Subtype.ext ((occupation_eq_iff (f ∘ σ) f).2 ⟨σ, rfl⟩))⟩
  left_inv c := by
    ext f
    exact apply_eq_of_occupation_eq c (occupationOf_arrange _)
  right_inv a := by
    funext n
    exact congrArg a (Subtype.ext (occupationOf_arrange n))
```

### `PhyslibColdAtoms.sum_energy_eq`

Energy of independent atoms: `∑ₖ ε(f k) = ∑ᵢ nᵢ εᵢ`.

```lean
theorem PhyslibColdAtoms.sum_energy_eq.{u_1} {ι : Type u_1} {N : ℕ} (ε : ι → ℝ) (f : Fin N → ι) :
  ∑ k, ε (f k) = (PhyslibColdAtoms.occupationOf f).sum fun i n => ↑n * ε i
```

### `PhyslibColdAtoms.energyOp`

The energy of independent atoms on symmetric states.

```lean
def PhyslibColdAtoms.energyOp.{u_1} {ι : Type u_1} {N : ℕ} (ε : ι → ℝ)
  (c : ↥(PhyslibColdAtoms.symmetricStates ι N)) : ↥(PhyslibColdAtoms.symmetricStates ι N)
```

Definition:

```lean
noncomputable def energyOp (ε : ι → ℝ) (c : symmetricStates ι N) : symmetricStates ι N :=
  ⟨fun f => ((∑ k, ε (f k) : ℝ) : ℂ) * c.1 f, fun σ f => by
    have h : ∑ k, ε ((f ∘ σ) k) = ∑ k, ε (f k) := Equiv.sum_comp σ fun k => ε (f k)
    simp only [h, c.2 σ f]⟩
```

### `PhyslibColdAtoms.byOccupation_energy`

**The energy is `∑ᵢ nᵢ εᵢ`** on the state with occupation numbers `n`.

```lean
theorem PhyslibColdAtoms.byOccupation_energy.{u_1} {ι : Type u_1} {N : ℕ} (ε : ι → ℝ)
  (c : ↥(PhyslibColdAtoms.symmetricStates ι N)) (n : { n // PhyslibColdAtoms.totalNumber n = N }) :
  (PhyslibColdAtoms.byOccupation ι N) (PhyslibColdAtoms.energyOp ε c) n =
    ↑((↑n).sum fun i k => ↑k * ε i) * (PhyslibColdAtoms.byOccupation ι N) c n
```
