# A flying atom in the whole light of its beams

Module `PhyslibColdAtoms.Scattering.WholeAtom`, source [`PhyslibColdAtoms/Scattering/WholeAtom.lean`](../../../PhyslibColdAtoms/Scattering/WholeAtom.lean).

## Overview

This file puts the parts together. An atom in the beams of light and in the quantum field, as in `LightField`, gets the further levels that it reaches only over steps far from the resonance, and these steps. All states then have a level, and the lasers between them are the electric field of the
beams, without the rotating-wave approximation, and the emission of photons. For light with a high enough frequency the pulses are as good as in the rotating-wave approximation up to any `z > 0`.

## Key results

* `LightAtom.atomLevel` : the levels of all states, `LightAtom.InField.energy_eq` : their energies.
* `LightAtom.whole` : the atom with further levels, `LightAtom.wholeCounter` : the steps far from the resonance.
* `LightAtom.InField.whole_mirror`, `LightAtom.InField.whole_split` : **the lasers are the electric field of both beams between all levels, and the emission of photons.**
* `LightAtom.exists_frequency_all` : one frequency is high enough for all light within some `q`.
* `LightAtom.InField.exists_frequency` : **for any `z > 0` the light is off by at most `z` more than in the rotating-wave approximation**, from some frequency on.

## Hypotheses

Any finite number of further levels. The emission of photons is taken near the resonance only. The frequency of the light and the momentum of its photons are independent of each other here: `exists_frequency` raises the first and keeps the second and the detuning. `PhotonDispersion` joins them.

## A. The levels of all states

### `PhyslibColdAtoms.Scattering.LightAtom.atomLevel`

**The level of each state**: the two states of an ideal pulse and the other rungs without photons, the states of `LightField`, and the further levels.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.atomLevel {K : Type} {N : ℕ} {ρ X Γ J : Type} (r : ρ → ℤ)
  (x : X → ℤ) (γ : Γ → ℤ) (level : J → PhyslibColdAtoms.Scattering.Level K N) :
  Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J →
    PhyslibColdAtoms.Scattering.Level K N
```

Definition:

```lean
def atomLevel (r : ρ → ℤ) (x : X → ℤ) (γ : Γ → ℤ) (level : J → Level K N) : Fin 2 ⊕ (ρ ⊕ (Dressed X Γ K N ⊕ J)) → Level K N :=
  Sum.elim (fun a => ⟨0, false, ![0, 1] a, 0⟩) (Sum.elim (fun q => ⟨0, false, r q, 0⟩) (Sum.elim (dressedLevel x γ) level))
```

### `PhyslibColdAtoms.Scattering.LightAtom.atomLevel_injective`

Each state has a level of its own.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.atomLevel_injective {K : Type} [Fintype K] {N : ℕ}
  {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ}
  {level : J → PhyslibColdAtoms.Scattering.Level K N}
  (R : PhyslibColdAtoms.Scattering.Rungs r (PhyslibColdAtoms.Scattering.dressedRung x))
  (inj : Function.Injective γ) (injl : Function.Injective level)
  (out : ∀ (f : J), (level f).block ≠ 0) :
  Function.Injective (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level)
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Rungs r (PhyslibColdAtoms.Scattering.dressedRung x)`
- `inj : Function.Injective γ`
- `injl : Function.Injective level`
- `out : ∀ (f : J), (level f).block ≠ 0`

## B. The atom

### `PhyslibColdAtoms.Scattering.LightAtom.furtherLevels`

**The further levels of the atom**, for light with the frequency `ω`.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.furtherLevels {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  (level : J → PhyslibColdAtoms.Scattering.Level K N)
  (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x))
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (ω : ℝ) :
  PhyslibColdAtoms.Scattering.LightAtom.Further A J
```

Definition:

```lean
noncomputable def furtherLevels : Further A J where
  around := M.levels level ℓ.mirror A.χ 0 A.mirror.duration 0 (fun v => √(A.mirrorProfile v)) A ℓ.photon ℓ.mirror.D ω
  around' φ := M.levels level ℓ.split (φ + A.freq * A.delay) 0 A.split.duration (A.mirror.duration + A.delay) (fun v => √(A.splitProfile v)) A ℓ.photon ℓ.mirror.D ω
  energy_eq _ := rfl
  free _ := M.kinetic₁_levelEnergy _
```

### `PhyslibColdAtoms.Scattering.LightAtom.whole`

**The atom with its further levels.**

```lean
def PhyslibColdAtoms.Scattering.LightAtom.whole {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  (level : J → PhyslibColdAtoms.Scattering.Level K N)
  (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x))
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (ω : ℝ) :
  PhyslibColdAtoms.Scattering.LightAtom A r
    (Sum.elim (PhyslibColdAtoms.Scattering.dressedRung x) fun x => none)
```

Definition:

```lean
noncomputable def whole : LightAtom A r (Sum.elim (dressedRung (Γ := Γ) (K := K) (N := N) x) fun _ : J => none) := ℓ.join (ℓ.furtherLevels level M ω)
```

### `PhyslibColdAtoms.Scattering.LightAtom.block_atomLevel`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.block_atomLevel {K : Type} {N : ℕ} {ρ X Γ J : Type}
  {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N}
  (i : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J) :
  (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i).block = 0 ∨
    ∃ f, i = Sum.inr (Sum.inr (Sum.inr f))
```

### `PhyslibColdAtoms.Scattering.LightAtom.couple_further`

The beams near the resonance don't reach the further states.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.couple_further {ρ J : Type} {r : ρ → ℤ} {ε : Type}
  {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ : ℝ} (f : J)
  (j : Fin 2 ⊕ ρ ⊕ ε ⊕ J) :
  F.couple φ₁ φ₂ r (Sum.elim m fun x => none) (Sum.inr (Sum.inr (Sum.inr f))) j = 0 ∧
    F.couple φ₁ φ₂ r (Sum.elim m fun x => none) j (Sum.inr (Sum.inr (Sum.inr f))) = 0
```

### `PhyslibColdAtoms.Scattering.LightAtom.light_further`

A further state is joined to further states only.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.light_further {ρ J : Type} {r : ρ → ℤ} {ε : Type}
  {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ T s₀ : ℝ}
  {h : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {E : Fin 2 ⊕ ρ → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {Q : PhyslibColdAtoms.Scattering.Lasers ε PhyslibColdAtoms.Scattering.Space3}
  {Q' : PhyslibColdAtoms.Scattering.Lasers J PhyslibColdAtoms.Scattering.Space3} (f : J)
  (j : Fin 2 ⊕ ρ ⊕ ε ⊕ J) (s : ℝ) :
  (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E (Q.side Q') r (Sum.elim m fun x => none) T s₀
            h).strength
        (Sum.inr (Sum.inr (Sum.inr f))) j s =
      PhyslibColdAtoms.Scattering.onFar (fun e e' => (Q.side Q').strength e e' s)
        (Sum.inr (Sum.inr (Sum.inr f))) j ∧
    (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E (Q.side Q') r (Sum.elim m fun x => none) T s₀
            h).strength
        j (Sum.inr (Sum.inr (Sum.inr f))) s =
      PhyslibColdAtoms.Scattering.onFar (fun e e' => (Q.side Q').strength e e' s) j
        (Sum.inr (Sum.inr (Sum.inr f)))
```

### `PhyslibColdAtoms.Scattering.LightAtom.light_eq_zero`

The rest of the light doesn't leave a block.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.light_eq_zero {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ}
  {level : J → PhyslibColdAtoms.Scattering.Level K N} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  {ω : ℝ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ T s₀ T' s₀' D : ℝ}
  {h h' : PhyslibColdAtoms.Scattering.Space3 → ℝ} {photon : PhyslibColdAtoms.Scattering.Space3}
  {E : Fin 2 ⊕ ρ → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {Q :
    PhyslibColdAtoms.Scattering.Lasers (PhyslibColdAtoms.Scattering.Dressed X Γ K N)
      PhyslibColdAtoms.Scattering.Space3}
  (out : ∀ (f : J), (level f).block ≠ 0)
  {i j : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J}
  (hb :
    (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i).block ≠
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j).block)
  (s : ℝ) :
  (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E
          (Q.side (M.levels level F φ₁ φ₂ T s₀ h A photon D ω)) r
          (Sum.elim (PhyslibColdAtoms.Scattering.dressedRung x) fun x => none) T' s₀' h').strength
      i j s =
    0
```

Hypotheses:

- `out : ∀ (f : J), (level f).block ≠ 0`
- `hb : (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i).block ≠ (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j).block`

### `PhyslibColdAtoms.Scattering.LightAtom.counter_apart`

The steps far from the resonance join other states than the rest of the light.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.counter_apart {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ}
  {level : J → PhyslibColdAtoms.Scattering.Level K N} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  {ω : ℝ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ T s₀ T' s₀' D : ℝ}
  {h h' : PhyslibColdAtoms.Scattering.Space3 → ℝ} {photon : PhyslibColdAtoms.Scattering.Space3}
  {E : Fin 2 ⊕ ρ → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {Q :
    PhyslibColdAtoms.Scattering.Lasers (PhyslibColdAtoms.Scattering.Dressed X Γ K N)
      PhyslibColdAtoms.Scattering.Space3}
  (out : ∀ (f : J), (level f).block ≠ 0) :
  (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E
        (Q.side (M.levels level F φ₁ φ₂ T s₀ h A photon D ω)) r
        (Sum.elim (PhyslibColdAtoms.Scattering.dressedRung x) fun x => none) T' s₀' h').Apart
    (PhyslibColdAtoms.Scattering.counter F φ₁ φ₂
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level))
```

Hypotheses:

- `out : ∀ (f : J), (level f).block ≠ 0`

### `PhyslibColdAtoms.Scattering.LightAtom.wholeCounter`

**All steps far from the resonance**, in both pulses.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.wholeCounter {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} (γ : Γ → ℤ)
  (level : J → PhyslibColdAtoms.Scattering.Level K N)
  (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x))
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (ω : ℝ) (out : ∀ (f : J), (level f).block ≠ 0) :
  (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Counter
```

Definition:

```lean
noncomputable def wholeCounter (out : ∀ f, (level f).block ≠ 0) : (ℓ.whole level M ω).Counter where
  mirror := counter ℓ.mirror A.χ 0 (atomLevel r x γ level)
  split φ := counter ℓ.split (φ + A.freq * A.delay) 0 (atomLevel r x γ level)
  mirror_apart := counter_apart out
  split_apart _ := counter_apart out
```

## C. The energies and the lasers of all states

### `PhyslibColdAtoms.Scattering.LightAtom.InField.energy_eq`

**The energies are those of the levels.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.InField.energy_eq {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ}
  {photon : PhyslibColdAtoms.Scattering.Space3} (e : ℓ.InField M γ photon)
  (i : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J)
  (κ : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.allEnergies (A.rungEnergy r)
      (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).around.energy i κ =
    M.levelEnergy A ℓ.photon ℓ.mirror.D ω
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i) κ
```

Hypotheses:

- `e : ℓ.InField M γ photon`

### `PhyslibColdAtoms.Scattering.LightAtom.rate_up`

The rates of an atom without photons, from and to its excited state.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.rate_up {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} (y : ℂ) (n k : ℤ) (q : PhyslibColdAtoms.Scattering.Photons K N) :
  M.levelRate F φ₁ φ₂ y { block := 0, up := false, rung := n, photons := 0 }
      { block := 0, up := true, rung := k, photons := q } =
    (if q = 0 then (starRingEnd ℂ) (F.amp φ₁ φ₂ k n) else 0) * y
```

### `PhyslibColdAtoms.Scattering.LightAtom.rate_eq_zero`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.rate_eq_zero {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {F : PhyslibColdAtoms.Scattering.LightFields}
  {φ₁ φ₂ : ℝ} (y : ℂ) {a b : PhyslibColdAtoms.Scattering.Level K N} (hb : a.block ≠ b.block) :
  M.levelRate F φ₁ φ₂ y a b = 0
```

Hypotheses:

- `hb : a.block ≠ b.block`

### `PhyslibColdAtoms.Scattering.LightAtom.light_levels`

The rest of the light between any two levels.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.light_levels {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ}
  {level : J → PhyslibColdAtoms.Scattering.Level K N} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  {ω : ℝ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ T s₀ D D' : ℝ}
  {h : PhyslibColdAtoms.Scattering.Space3 → ℝ} {photon photon' : PhyslibColdAtoms.Scattering.Space3}
  {E : Fin 2 ⊕ ρ → PhyslibColdAtoms.Scattering.Space3 → ℝ} (out : ∀ (f : J), (level f).block ≠ 0)
  {Q :
    PhyslibColdAtoms.Scattering.Lasers (PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J)
      PhyslibColdAtoms.Scattering.Space3}
  (hQ :
    Q =
      (PhyslibColdAtoms.Scattering.FieldModes.around x γ M F φ₁ φ₂ T s₀ h A photon D).side
        (M.levels level F φ₁ φ₂ T s₀ h A photon' D' ω))
  (i j : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J) (s : ℝ)
  (v : PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E Q r
            (Sum.elim (PhyslibColdAtoms.Scattering.dressedRung x) fun x => none) T s₀ h).strength
        i j s *
      (PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E Q r
            (Sum.elim (PhyslibColdAtoms.Scattering.dressedRung x) fun x => none) T s₀ h).profile
        i j v =
    M.levelRate F φ₁ φ₂ (↑(if s ∈ Set.Ico s₀ (s₀ + T) then F.shape (s - s₀) / 2 else 0) * ↑(h v))
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i)
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j)
```

Hypotheses:

- `out : ∀ (f : J), (level f).block ≠ 0`
- `hQ : Q = (PhyslibColdAtoms.Scattering.FieldModes.around x γ M F φ₁ φ₂ T s₀ h A photon D).side (M.levels level F φ₁ φ₂ T s₀ h A photon' D' ω)`

### `PhyslibColdAtoms.Scattering.LightAtom.InField.around_eq`

What the atom in the field is made of.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.InField.around_eq {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ : Type} {r : ρ → ℤ} {x : X → ℤ}
  {γ : Γ → ℤ}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {photon : PhyslibColdAtoms.Scattering.Space3}
  (e : ℓ.InField M γ photon) :
  ℓ.around =
      PhyslibColdAtoms.Scattering.FieldModes.around x γ M ℓ.mirror A.χ 0 A.mirror.duration 0
        (fun v => √(A.mirrorProfile v)) A ℓ.photon ℓ.mirror.D ∧
    ∀ (φ : ℝ),
      ℓ.around' φ =
        PhyslibColdAtoms.Scattering.FieldModes.around x γ M ℓ.split (φ + A.freq * A.delay) 0
          A.split.duration (A.mirror.duration + A.delay) (fun v => √(A.splitProfile v)) A ℓ.photon
          ℓ.mirror.D
```

Hypotheses:

- `e : ℓ.InField M γ photon`

### `PhyslibColdAtoms.Scattering.FieldModes.dipoleRate`

**The electric field of the beams and the emission of photons**, between the levels `a` and `b`: `y` is the strength of the field. The atom goes from `b` to `a`.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.dipoleRate {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (F : PhyslibColdAtoms.Scattering.LightFields)
  (φ₁ φ₂ : ℝ) (y : ℂ) (a b : PhyslibColdAtoms.Scattering.Level K N) : ℂ
```

Definition:

```lean
noncomputable def _root_.PhyslibColdAtoms.Scattering.FieldModes.dipoleRate (M : FieldModes K) (F : LightFields) (φ₁ φ₂ : ℝ) (y : ℂ) (a b : Level K N) : ℂ := (F.dip φ₁ φ₂ b a + conj (F.dip φ₁ φ₂ a b)) * y + (M.fall b a + conj (M.fall a b))
```

### `PhyslibColdAtoms.Scattering.LightAtom.dipoleRate_eq`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.dipoleRate_eq.{u_1} {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) (y : ℂ) {ι : Type u_1}
  (L : ι → PhyslibColdAtoms.Scattering.Level K N) (i j : ι) :
  M.dipoleRate F φ₁ φ₂ y (L i) (L j) =
    M.levelRate F φ₁ φ₂ y (L i) (L j) + PhyslibColdAtoms.Scattering.counter F φ₁ φ₂ L i j * y
```

### `PhyslibColdAtoms.Scattering.LightAtom.InField.whole_mirror`

**The lasers of the mirror pulse are the electric field of its two beams between all levels**, `w₁ cos(k₁x - ω₁s) + w₂ cos(k₂x - ω₂s)`, and the emission of photons.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.InField.whole_mirror {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ}
  {photon : PhyslibColdAtoms.Scattering.Space3} (e : ℓ.InField M γ photon) [Fintype ρ] [Fintype X]
  [Fintype Γ] [Fintype J] (out : ∀ (f : J), (level f).block ≠ 0)
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Beams D₁ B w w' V β Y gM gS)
  (i j : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J) (s : ℝ)
  (v : PhyslibColdAtoms.Scattering.Space3) :
  (((PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).lasers c).mirror
            ()).strength
        i j s *
      (((PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).lasers c).mirror
            ()).profile
        i j v =
    M.dipoleRate ℓ.mirror A.χ 0
      (↑(if s ∈ Set.Ico 0 (0 + A.mirror.duration) then ℓ.mirror.shape (s - 0) / 2 else 0) *
        ↑√(A.mirrorProfile v))
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i)
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j)
```

Hypotheses:

- `e : ℓ.InField M γ photon`
- `out : ∀ (f : J), (level f).block ≠ 0`
- `c : (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Beams D₁ B w w' V β Y gM gS`

### `PhyslibColdAtoms.Scattering.LightAtom.InField.whole_split`

**The same for the splitting pulse.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.InField.whole_split {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ}
  {photon : PhyslibColdAtoms.Scattering.Space3} (e : ℓ.InField M γ photon) [Fintype ρ] [Fintype X]
  [Fintype Γ] [Fintype J] (out : ∀ (f : J), (level f).block ≠ 0)
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Beams D₁ B w w' V β Y gM gS)
  (φ : ℝ) (i j : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J) (s : ℝ)
  (v : PhyslibColdAtoms.Scattering.Space3) :
  (((PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).lasers c).split ()
            φ).strength
        i j s *
      (((PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).lasers c).split ()
            φ).profile
        i j v =
    M.dipoleRate ℓ.split (φ + A.freq * A.delay) 0
      (↑(if
              s ∈
                Set.Ico (A.mirror.duration + A.delay)
                  (A.mirror.duration + A.delay + A.split.duration) then
            ℓ.split.shape (s - (A.mirror.duration + A.delay)) / 2
          else 0) *
        ↑√(A.splitProfile v))
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i)
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j)
```

Hypotheses:

- `e : ℓ.InField M γ photon`
- `out : ∀ (f : J), (level f).block ≠ 0`
- `c : (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Beams D₁ B w w' V β Y gM gS`

### `PhyslibColdAtoms.Scattering.LightAtom.exists_rate_all`

The states that don't belong to the plain ladder change at most at a rate `a` that knows nothing of the frequency of the light. One `a` holds for all light within `q` that comes in the fields `F` and `F'`.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.exists_rate_all {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) {ρ X Γ J : Type} (r : ρ → ℤ) (x : X → ℤ) (γ : Γ → ℤ)
  [Fintype X] [Fintype Γ] [Fintype J] (F F' : PhyslibColdAtoms.Scattering.LightFields) (B q : ℝ)
  (level : J → PhyslibColdAtoms.Scattering.Level K N) :
  ∃ a,
    0 ≤ a ∧
      ∀ {M : PhyslibColdAtoms.Scattering.FieldModes K} {photon : PhyslibColdAtoms.Scattering.Space3}
        {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)},
        ℓ.InField M γ photon →
          ℓ.mirror = F →
            ℓ.split = F' →
              M.Within photon q →
                (∀ (κ : PhyslibColdAtoms.Scattering.Space3),
                    A.mirrorBeam.strength κ ≤ B ∧ A.splitBeam.strength κ ≤ B) →
                  ∀ (ω s : ℝ) (v : PhyslibColdAtoms.Scattering.Space3)
                    (y : PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J → ℂ),
                    ‖PhyslibColdAtoms.Scattering.vec
                            (PhyslibColdAtoms.Scattering.through
                              (fun e e' =>
                                (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M
                                          ω).around.strength
                                    e e' s *
                                  (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M
                                          ω).around.profile
                                    e e' v)
                              y)‖ ≤
                        a * ‖PhyslibColdAtoms.Scattering.vec y‖ ∧
                      ∀ (φ : ℝ),
                        ‖PhyslibColdAtoms.Scattering.vec
                              (PhyslibColdAtoms.Scattering.through
                                (fun e e' =>
                                  ((PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).around'
                                          φ).strength
                                      e e' s *
                                    ((PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M
                                              ω).around'
                                          φ).profile
                                      e e' v)
                                y)‖ ≤
                          a * ‖PhyslibColdAtoms.Scattering.vec y‖
```

### `PhyslibColdAtoms.Scattering.LightAtom.Beams.whole`

The bounds on the light hold for the atom with its further levels.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Beams.whole {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} [Fintype X] [Fintype Γ] [Fintype J]
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : ℓ.Beams D₁ B w w' V β Y gM gS) (level : J → PhyslibColdAtoms.Scattering.Level K N) (ω : ℝ) :
  (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Beams D₁ B w w' V β Y gM gS
```

Hypotheses:

- `c : ℓ.Beams D₁ B w w' V β Y gM gS`

### `PhyslibColdAtoms.Scattering.LightAtom.Even.whole`

The profiles stay uniformly continuous.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Even.whole {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} (h : ℓ.Even)
  (level : J → PhyslibColdAtoms.Scattering.Level K N) (ω : ℝ) :
  (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Even
```

Hypotheses:

- `h : ℓ.Even`

### `PhyslibColdAtoms.Scattering.LightAtom.exists_frequency_all`

**The same frequency is high enough for all light within `q`** that comes in the fields `F` and `F'`: from there on it is as good as in the rotating-wave approximation, up to any `z > 0`.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.exists_frequency_all {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N} [Fintype ρ] [Fintype X]
  [Fintype Γ] [Fintype J] (F F' : PhyslibColdAtoms.Scattering.LightFields)
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS R z : ℝ} (q : ℝ)
  (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R) (inj : Function.Injective γ) (injl : Function.Injective level)
  (out : ∀ (f : J), (level f).block ≠ 0) (hz : 0 < z) :
  ∃ ω₀,
    ∀ {M : PhyslibColdAtoms.Scattering.FieldModes K} {photon : PhyslibColdAtoms.Scattering.Space3}
      {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)},
      ℓ.InField M γ photon →
        ℓ.mirror = F →
          ℓ.split = F' →
            M.Within photon q →
              ℓ.Beams D₁ B w w' V β Y gM gS →
                ∀ ω ≥ ω₀,
                  ∃ a G,
                    (PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).Fast D₁ a
                        G ∧
                      PhyslibColdAtoms.Scattering.LightAtom.Counter.off
                          (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω) w w' V β Y a G ≤
                        ℓ.off w w' V β Y + z
```

Hypotheses:

- `hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R`
- `inj : Function.Injective γ`
- `injl : Function.Injective level`
- `out : ∀ (f : J), (level f).block ≠ 0`
- `hz : 0 < z`

### `PhyslibColdAtoms.Scattering.LightAtom.InField.exists_frequency`

**Light with a high enough frequency is as good as in the rotating-wave approximation**, up to any `z > 0`, for momenta in a ball. The further levels may be any finite number, in any blocks.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.InField.exists_frequency {K : Type} [Fintype K]
  [DecidableEq K] {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ}
  {x : X → ℤ} {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {photon : PhyslibColdAtoms.Scattering.Space3}
  (e : ℓ.InField M γ photon) [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J]
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS R z : ℝ}
  (c : ℓ.Beams D₁ B w w' V β Y gM gS) (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R) (inj : Function.Injective γ)
  (injl : Function.Injective level) (out : ∀ (f : J), (level f).block ≠ 0) (hz : 0 < z) :
  ∃ ω₀,
    ∀ ω ≥ ω₀,
      ∃ a G,
        (PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).Fast D₁ a G ∧
          PhyslibColdAtoms.Scattering.LightAtom.Counter.off
              (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω) w w' V β Y a G ≤
            ℓ.off w w' V β Y + z
```

Hypotheses:

- `e : ℓ.InField M γ photon`
- `c : ℓ.Beams D₁ B w w' V β Y gM gS`
- `hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R`
- `inj : Function.Injective γ`
- `injl : Function.Injective level`
- `out : ∀ (f : J), (level f).block ≠ 0`
- `hz : 0 < z`
