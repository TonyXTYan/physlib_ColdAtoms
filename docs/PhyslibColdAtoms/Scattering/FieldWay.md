# The quantum field on the flight between the pulses

Module `PhyslibColdAtoms.Scattering.FieldWay`, source [`PhyslibColdAtoms/Scattering/FieldWay.lean`](../../../PhyslibColdAtoms/Scattering/FieldWay.lean).

## Overview

On the flight between the pulses there are no beams, but the atom still couples to the modes of the quantum field. An atom in its ground state without photons can't emit one and keep the energy. It can only go up and emit a virtual photon, and such a step lacks about twice the energy of the light. So the field hardly changes the atom. What is
left is a small shift of its energy, which adds up over the flight.

## Key results

* `LightAtom.onTheWay`, `LightAtom.onTheWay_apply` : **the coupling on the way is the whole electric dipole coupling to the field of the modes**, between all levels.
* `Lasers.Turns.stays` : a state that no coupling leaves stays as it is.
* `LightAtom.exists_frequency_way_all` : one frequency is high enough for all light within some `q`.
* `LightAtom.InField.exists_frequency_way` : **for light with a high enough frequency the field changes the atom on the way as little as we like.**

## Hypotheses

Those of `DipoleAtom`: an atom with a finite number of levels, a finite number of modes and photons, and at the start the atom in its ground state without photons. The frequency that is high enough depends on the time of the flight.

## A. States that nothing acts on

### `PhyslibColdAtoms.Scattering.turnRate_sub`

```lean
theorem PhyslibColdAtoms.Scattering.turnRate_sub.{u_1, u_2} {S : Type u_1} {ι : Type u_2} [Fintype ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {u : S → S} (s : ℝ) (κ : S)
  (x y : EuclideanSpace ℂ ι) : L.turnRate u s κ (x - y) = L.turnRate u s κ x - L.turnRate u s κ y
```

### `PhyslibColdAtoms.Scattering.turnRate_single`

```lean
theorem PhyslibColdAtoms.Scattering.turnRate_single.{u_1, u_2} {S : Type u_1} {ι : Type u_2} [Fintype ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {u : S → S} [DecidableEq ι] {b : ι}
  (z : ∀ (i : ι) (s : ℝ), L.strength i b s = 0) (s : ℝ) (κ : S) :
  L.turnRate u s κ (EuclideanSpace.single b 1) = 0
```

Hypotheses:

- `z : ∀ (i : ι) (s : ℝ), L.strength i b s = 0`

### `PhyslibColdAtoms.Scattering.Lasers.Turns.stays`

**A state that no coupling leaves stays as it is.**

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Turns.stays.{u_1, u_2} {S : Type u_1} {ι : Type u_2} [Fintype ι]
  {L : PhyslibColdAtoms.Scattering.Lasers ι S} {u : S → S} [DecidableEq ι] [MeasurableSpace S]
  (hH : L.Hermitian) {σ₀ σ₁ : ℝ} (hs : σ₀ ≤ σ₁) {W : ℝ → S → Matrix ι ι ℂ} (h : L.Turns u σ₀ σ₁ W)
  (W0 : ∀ (κ : S), W σ₀ κ = 1) {b : ι} (z : ∀ (i : ι) (s : ℝ), L.strength i b s = 0) (κ : S) :
  PhyslibColdAtoms.Scattering.Lasers.amplitudes W κ b σ₁ = EuclideanSpace.single b 1
```

Hypotheses:

- `hH : L.Hermitian`
- `hs : σ₀ ≤ σ₁`
- `h : L.Turns u σ₀ σ₁ W`
- `W0 : ∀ (κ : S), W σ₀ κ = 1`
- `z : ∀ (i : ι) (s : ℝ), L.strength i b s = 0`

### `PhyslibColdAtoms.Scattering.NearIdeal.of_stays`

**So it is one that the way leaves alone.**

```lean
theorem PhyslibColdAtoms.Scattering.NearIdeal.of_stays {ρ : Type} [Fintype ρ] [DecidableEq ρ]
  {L : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) PhyslibColdAtoms.Scattering.Space3} {A B : ℝ}
  (hL : L.OneAtom A B) {σ₀ σ₁ : ℝ} (hs : σ₀ ≤ σ₁) (D₁ : Set PhyslibColdAtoms.Scattering.Space3)
  (a : Fin 2) (z : ∀ (i : Fin 2 ⊕ ρ) (s : ℝ), L.strength i (Sum.inl a) s = 0) :
  PhyslibColdAtoms.Scattering.NearIdeal L (fun x x_1 => 1) (fun x => 0) σ₀ σ₁ D₁ a 1 0
```

Hypotheses:

- `hL : L.OneAtom A B`
- `hs : σ₀ ≤ σ₁`
- `z : ∀ (i : Fin 2 ⊕ ρ) (s : ℝ), L.strength i (Sum.inl a) s = 0`

## B. The atom in the quantum field, without beams

### `PhyslibColdAtoms.Scattering.LightAtom.emission`

**The emission of photons alone**, with all states of the atom: the lasers of the atom with beams that last no time.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.emission {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} (γ : Γ → ℤ)
  (level : J → PhyslibColdAtoms.Scattering.Level K N)
  (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x))
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (ω : ℝ) :
  PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J)
    PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def emission : Lasers (Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) Space3 :=
  lightLasers ℓ.mirror 0 0 (A.rungEnergy r) ((M.around x γ ℓ.mirror 0 0 0 0 (fun _ => 1) A ℓ.photon ℓ.mirror.D).side (M.levels level ℓ.mirror 0 0 0 0 (fun _ => 1) A ℓ.photon ℓ.mirror.D ω)) r (Sum.elim (dressedRung (Γ := Γ) (K := K) (N := N) x) fun _ : J => none) 0 0 fun _ => 1
```

### `PhyslibColdAtoms.Scattering.LightAtom.onTheWay`

**The whole coupling of the atom to the modes of the field on the way**, from the time `s₀` to the time `s₁`: with the virtual photons.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.onTheWay {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} (γ : Γ → ℤ)
  (level : J → PhyslibColdAtoms.Scattering.Level K N)
  (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x))
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (ω s₀ s₁ : ℝ) :
  PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J)
    PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def onTheWay (s₀ s₁ : ℝ) : Lasers (Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J))) Space3 := (ℓ.emission γ level M ω).withFar (M.virtual (atomLevel r x γ level)) (fun _ => 1) s₀ (s₁ - s₀) fun _ => 1
```

### `PhyslibColdAtoms.Scattering.LightAtom.emission_eq_zero`

The emission of photons doesn't act on the atom in its ground state without photons.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.emission_eq_zero {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ}
  (i : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J) (a : Fin 2) (s : ℝ) :
  (PhyslibColdAtoms.Scattering.LightAtom.emission γ level ℓ M ω).strength i (Sum.inl a) s = 0
```

### `PhyslibColdAtoms.Scattering.LightAtom.emission_apart`

It joins other states than the virtual photons do.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.emission_apart {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ}
  {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ} (out : ∀ (f : J), (level f).block ≠ 0) :
  (PhyslibColdAtoms.Scattering.LightAtom.emission γ level ℓ M ω).Apart
    (M.virtual (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level))
```

Hypotheses:

- `out : ∀ (f : J), (level f).block ≠ 0`

### `PhyslibColdAtoms.Scattering.LightAtom.emission_apply`

**The emission of photons between any two levels.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.emission_apply {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ}
  {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ} (out : ∀ (f : J), (level f).block ≠ 0)
  (i j : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J) (s : ℝ)
  (v : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.LightAtom.emission γ level ℓ M ω).strength i j s *
      (PhyslibColdAtoms.Scattering.LightAtom.emission γ level ℓ M ω).profile i j v =
    M.fall (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j)
        (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i) +
      (starRingEnd ℂ)
        (M.fall (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i)
          (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j))
```

Hypotheses:

- `out : ∀ (f : J), (level f).block ≠ 0`

### `PhyslibColdAtoms.Scattering.LightAtom.onTheWay_apply`

**The coupling on the way is that to the electric field of the modes**, and nothing else, between all levels.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.onTheWay_apply {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ}
  {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ} (out : ∀ (f : J), (level f).block ≠ 0)
  {s₀ s₁ s : ℝ} (hs : s ∈ Set.Ico s₀ s₁)
  (i j : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J)
  (v : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.LightAtom.onTheWay γ level ℓ M ω s₀ s₁).strength i j s *
      (PhyslibColdAtoms.Scattering.LightAtom.onTheWay γ level ℓ M ω s₀ s₁).profile i j v =
    M.shake (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j)
        (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i) +
      (starRingEnd ℂ)
        (M.shake (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i)
          (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j))
```

Hypotheses:

- `out : ∀ (f : J), (level f).block ≠ 0`
- `hs : s ∈ Set.Ico s₀ s₁`

### `PhyslibColdAtoms.Scattering.LightAtom.side_everywhere`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.side_everywhere.{u_1, u_2, u_3} {ε₁ : Type u_1}
  {ε₂ : Type u_2} {S : Type u_3} {P : PhyslibColdAtoms.Scattering.Lasers ε₁ S}
  {Q : PhyslibColdAtoms.Scattering.Lasers ε₂ S} (hP : P.Everywhere) (hQ : Q.Everywhere) :
  (P.side Q).Everywhere
```

Hypotheses:

- `hP : P.Everywhere`
- `hQ : Q.Everywhere`

### `PhyslibColdAtoms.Scattering.LightAtom.around_everywhere`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.around_everywhere {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {X Γ : Type} {x : X → ℤ} {γ : Γ → ℤ}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ T s₀ D : ℝ} {photon : PhyslibColdAtoms.Scattering.Space3} :
  (PhyslibColdAtoms.Scattering.FieldModes.around x γ M F φ₁ φ₂ T s₀ (fun x => 1) A photon
      D).Everywhere
```

### `PhyslibColdAtoms.Scattering.LightAtom.levels_everywhere`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.levels_everywhere {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {J : Type}
  {level : J → PhyslibColdAtoms.Scattering.Level K N} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  {ω : ℝ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ T s₀ D : ℝ}
  {photon : PhyslibColdAtoms.Scattering.Space3} :
  (M.levels level F φ₁ φ₂ T s₀ (fun x => 1) A photon D ω).Everywhere
```

### `PhyslibColdAtoms.Scattering.LightAtom.light_everywhere`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.light_everywhere.{u_1, u_2} {ρ : Type} {r : ρ → ℤ}
  {S : Type u_1} {ε : Type u_2} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ T s₀ : ℝ}
  {E : Fin 2 ⊕ ρ → S → ℝ} {Q : PhyslibColdAtoms.Scattering.Lasers ε S} {m : ε → Option ℤ}
  (hQ : Q.Everywhere) :
  (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E Q r m T s₀ fun x => 1).Everywhere
```

Hypotheses:

- `hQ : Q.Everywhere`

### `PhyslibColdAtoms.Scattering.LightAtom.onTheWay_everywhere`

It is the same everywhere.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.onTheWay_everywhere {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ} (s₀ s₁ : ℝ) :
  (PhyslibColdAtoms.Scattering.LightAtom.onTheWay γ level ℓ M ω s₀ s₁).Everywhere
```

### `PhyslibColdAtoms.Scattering.LightAtom.emission_oneAtom`

The emission of photons is a proper motion of one atom.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.emission_oneAtom {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ} [Fintype ρ] [Fintype X] [Fintype Γ]
  [Fintype J] : ∃ B, (PhyslibColdAtoms.Scattering.LightAtom.emission γ level ℓ M ω).OneAtom B 1
```

### `PhyslibColdAtoms.Scattering.LightAtom.onTheWay_wayLasers`

**On the way all of this is a proper motion.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.onTheWay_wayLasers {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ} [Fintype ρ] [Fintype X] [Fintype Γ]
  [Fintype J] (out : ∀ (f : J), (level f).block ≠ 0) (s₀ s₁ : ℝ) :
  PhyslibColdAtoms.Scattering.WayLasers
    (PhyslibColdAtoms.Scattering.LightAtom.onTheWay γ level ℓ M ω s₀ s₁)
```

Hypotheses:

- `out : ∀ (f : J), (level f).block ≠ 0`

### `PhyslibColdAtoms.Scattering.LightAtom.InField.emission_energy`

The energies are those of the atom in the light.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.InField.emission_energy {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ}
  {photon : PhyslibColdAtoms.Scattering.Space3} (e : ℓ.InField M γ photon)
  (i : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J)
  (κ : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.LightAtom.emission γ level ℓ M ω).energy i κ =
    M.levelEnergy A ℓ.photon ℓ.mirror.D ω
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i) κ
```

Hypotheses:

- `e : ℓ.InField M γ photon`

### `PhyslibColdAtoms.Scattering.LightAtom.exists_frequency_way_all`

**The same frequency is high enough for all light within `q`** with the detuning `D`: from there on the field changes the atom on the way as little as we like.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.exists_frequency_way_all {K : Type} [Fintype K]
  [DecidableEq K] {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ}
  {x : X → ℤ} {γ : Γ → ℤ} [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J]
  [DecidableEq (ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J)] (D q : ℝ)
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {R z : ℝ} (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R)
  (level : J → PhyslibColdAtoms.Scattering.Level K N) (out : ∀ (f : J), (level f).block ≠ 0)
  (hz : 0 < z) (T : ℝ) :
  ∃ ω₀,
    ∀ {M : PhyslibColdAtoms.Scattering.FieldModes K} {photon : PhyslibColdAtoms.Scattering.Space3}
      {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)},
      ℓ.InField M γ photon →
        ℓ.mirror.D = D →
          M.Within photon q →
            ∀ ω ≥ ω₀,
              ∀ (s₀ s₁ : ℝ),
                s₀ ≤ s₁ →
                  s₁ - s₀ ≤ T →
                    PhyslibColdAtoms.Scattering.IdleWay
                      (PhyslibColdAtoms.Scattering.LightAtom.onTheWay γ level ℓ M ω s₀ s₁) D₁ s₀ s₁
                      z
```

Hypotheses:

- `hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R`
- `out : ∀ (f : J), (level f).block ≠ 0`
- `hz : 0 < z`

### `PhyslibColdAtoms.Scattering.LightAtom.InField.exists_frequency_way`

**For light with a high enough frequency the field changes the atom on the way as little as we like**, for a way that takes at most the time `T`. The energy that a virtual photon lacks is about twice that of the light, so it shifts the atom only a little, but this shift adds up over the flight. So a longer flight needs a higher frequency.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.InField.exists_frequency_way {K : Type} [Fintype K]
  [DecidableEq K] {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ}
  {x : X → ℤ} {γ : Γ → ℤ}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J]
  [DecidableEq (ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J)]
  {photon : PhyslibColdAtoms.Scattering.Space3} (e : ℓ.InField M γ photon)
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {R z : ℝ} (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R)
  (level : J → PhyslibColdAtoms.Scattering.Level K N) (out : ∀ (f : J), (level f).block ≠ 0)
  (hz : 0 < z) (T : ℝ) :
  ∃ ω₀,
    ∀ ω ≥ ω₀,
      ∀ (s₀ s₁ : ℝ),
        s₀ ≤ s₁ →
          s₁ - s₀ ≤ T →
            PhyslibColdAtoms.Scattering.IdleWay
              (PhyslibColdAtoms.Scattering.LightAtom.onTheWay γ level ℓ M ω s₀ s₁) D₁ s₀ s₁ z
```

Hypotheses:

- `e : ℓ.InField M γ photon`
- `hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R`
- `out : ∀ (f : J), (level f).block ≠ 0`
- `hz : 0 < z`
