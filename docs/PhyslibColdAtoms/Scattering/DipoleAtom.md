# A flying atom with the whole electric dipole coupling

Module `PhyslibColdAtoms.Scattering.DipoleAtom`, source [`PhyslibColdAtoms/Scattering/DipoleAtom.lean`](../../../PhyslibColdAtoms/Scattering/DipoleAtom.lean).

## Overview

The atom of `WholeAtom` feels the whole electric field of the beams, and it emits photons near the resonance. This file adds the steps with virtual photons. Then no rotating-wave approximation is left during the pulses: the atom goes up or down, and in each step it takes up a photon from one of the beams or from a mode
of the field, or gives one to it.

## Key results

* `LightAtom.dipoleLasers` : the lasers with all of these steps.
* `LightAtom.InField.dipole_mirror`, `LightAtom.InField.dipole_split` : **they are the coupling to the electric field of the beams and of the modes, between all levels.**
* `LightAtom.exists_frequency_dipole_all` : one frequency is high enough for all light within some `q`.
* `LightAtom.InField.exists_frequency_dipole` : **for light with a high enough frequency the virtual photons change the pulses as little as we like.**
* `SixTail.dipole_trials_two_gaussian_chsh_square` : **two Gaussian atoms reach `S > 2√2 - δ - ε - C' g/l` without the rotating-wave approximation.**
* `exists_dipole_beams` : such light exists.

## Hypotheses

Those of `WholeAtom` without the rotating-wave approximation for the emission. The beams are classical, and the atom has a finite number of levels, with a finite number of modes and photons. The coupling to the modes acts during the times `[0, σ]` and `[ρ₀, ρ']` around the two pulses, and not on the flight between them.

## A. The lasers

### `PhyslibColdAtoms.Scattering.LightAtom.virtual_apart`

The steps with virtual photons join other states than the beams and the emission do.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.virtual_apart {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} {γ : Γ → ℤ}
  {level : J → PhyslibColdAtoms.Scattering.Level K N} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  {ω : ℝ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ T s₀ T' s₀' T'' s₀'' D : ℝ}
  {p : ℝ → ℝ} {h h' h'' : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {photon : PhyslibColdAtoms.Scattering.Space3}
  {E : Fin 2 ⊕ ρ → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {Q :
    PhyslibColdAtoms.Scattering.Lasers (PhyslibColdAtoms.Scattering.Dressed X Γ K N)
      PhyslibColdAtoms.Scattering.Space3}
  (out : ∀ (f : J), (level f).block ≠ 0) :
  ((PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E
            (Q.side (M.levels level F φ₁ φ₂ T s₀ h A photon D ω)) r
            (Sum.elim (PhyslibColdAtoms.Scattering.dressedRung x) fun x => none) T' s₀' h').withFar
        (PhyslibColdAtoms.Scattering.counter F φ₁ φ₂
          (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level))
        p s₀'' T'' h'').Apart
    (M.virtual (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level))
```

Hypotheses:

- `out : ∀ (f : J), (level f).block ≠ 0`

### `PhyslibColdAtoms.Scattering.LightAtom.virtual_apart_mirror`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.virtual_apart_mirror {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ} (out : ∀ (f : J), (level f).block ≠ 0) :
  ((PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).mirrorLight.withFar
        (PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).mirror
        (fun s => ℓ.mirror.shape s / 2) 0 A.mirror.duration fun v => √(A.mirrorProfile v)).Apart
    (M.virtual (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level))
```

Hypotheses:

- `out : ∀ (f : J), (level f).block ≠ 0`

### `PhyslibColdAtoms.Scattering.LightAtom.virtual_apart_split`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.virtual_apart_split {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ} (out : ∀ (f : J), (level f).block ≠ 0)
  (φ : ℝ) :
  (((PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).splitLight φ).withFar
        ((PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).split φ)
        (fun s => ℓ.split.shape s / 2) (A.mirror.duration + A.delay) A.split.duration fun v =>
        √(A.splitProfile v)).Apart
    (M.virtual (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level))
```

Hypotheses:

- `out : ∀ (f : J), (level f).block ≠ 0`

### `PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers`

**The lasers of an atom with the whole electric dipole coupling**: to the field of the beams, and during the times `[0, σ]` and `[ρ₀, ρ']` to the modes of the field.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ} (γ : Γ → ℤ)
  {level : J → PhyslibColdAtoms.Scattering.Level K N} [Fintype ρ] [Fintype X] [Fintype Γ]
  [Fintype J]
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (out : ∀ (f : J), (level f).block ≠ 0)
  (c : (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Beams D₁ B w w' V β Y gM gS)
  (σ ρ₀ ρ' : ℝ) :
  PhyslibColdAtoms.Scattering.AtomLasers A (ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J)
    Unit (max 1 B)
```

Definition:

```lean
noncomputable def dipoleLasers (out : ∀ f, (level f).block ≠ 0) (c : (ℓ.whole level M ω).Beams D₁ B w w' V β Y gM gS) (σ ρ₀ ρ' : ℝ) : AtomLasers A (ρ ⊕ (Dressed X Γ K N ⊕ J)) Unit (max 1 B) :=
  ((ℓ.wholeCounter γ level M ω out).lasers c).always (M.virtual (atomLevel r x γ level)) σ ρ₀ ρ' (le_max_left _ _) (virtual_apart_mirror out) (virtual_apart_split out)
```

### `PhyslibColdAtoms.Scattering.FieldModes.wholeRate`

**The coupling to the electric field of the beams and of the modes** between the levels `a` and `b`. `y` is the strength of the beams.

```lean
def PhyslibColdAtoms.Scattering.FieldModes.wholeRate {K : Type} [Fintype K] [DecidableEq K] {N : ℕ}
  (M : PhyslibColdAtoms.Scattering.FieldModes K) (F : PhyslibColdAtoms.Scattering.LightFields)
  (φ₁ φ₂ : ℝ) (y : ℂ) (a b : PhyslibColdAtoms.Scattering.Level K N) : ℂ
```

Definition:

```lean
noncomputable def _root_.PhyslibColdAtoms.Scattering.FieldModes.wholeRate (M : FieldModes K) (F : LightFields) (φ₁ φ₂ : ℝ) (y : ℂ) (a b : Level K N) : ℂ := (F.dip φ₁ φ₂ b a + conj (F.dip φ₁ φ₂ a b)) * y + (M.shake b a + conj (M.shake a b))
```

### `PhyslibColdAtoms.Scattering.LightAtom.wholeRate_eq`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.wholeRate_eq.{u_1} {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {M : PhyslibColdAtoms.Scattering.FieldModes K}
  (F : PhyslibColdAtoms.Scattering.LightFields) (φ₁ φ₂ : ℝ) (y : ℂ) {ι : Type u_1}
  (L : ι → PhyslibColdAtoms.Scattering.Level K N) (i j : ι) :
  M.wholeRate F φ₁ φ₂ y (L i) (L j) = M.dipoleRate F φ₁ φ₂ y (L i) (L j) + M.virtual L i j
```

### `PhyslibColdAtoms.Scattering.LightAtom.InField.dipole_mirror`

**During the mirror pulse the atom has the whole electric dipole coupling.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.InField.dipole_mirror {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N} [Fintype ρ] [Fintype X]
  [Fintype Γ] [Fintype J]
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  {photon : PhyslibColdAtoms.Scattering.Space3} (e : ℓ.InField M γ photon)
  (out : ∀ (f : J), (level f).block ≠ 0)
  (c : (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Beams D₁ B w w' V β Y gM gS)
  {σ ρ₀ ρ' : ℝ} (i j : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J) {s : ℝ}
  (hs : s ∈ Set.Ico 0 σ) (v : PhyslibColdAtoms.Scattering.Space3) :
  ((PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers γ out c σ ρ₀ ρ').mirror ()).strength i j s *
      ((PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers γ out c σ ρ₀ ρ').mirror ()).profile i j
        v =
    M.wholeRate ℓ.mirror A.χ 0
      (↑(if s ∈ Set.Ico 0 (0 + A.mirror.duration) then ℓ.mirror.shape (s - 0) / 2 else 0) *
        ↑√(A.mirrorProfile v))
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level i)
      (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level j)
```

Hypotheses:

- `e : ℓ.InField M γ photon`
- `out : ∀ (f : J), (level f).block ≠ 0`
- `c : (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Beams D₁ B w w' V β Y gM gS`
- `hs : s ∈ Set.Ico 0 σ`

### `PhyslibColdAtoms.Scattering.LightAtom.InField.dipole_split`

**The same during the splitting pulse.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.InField.dipole_split {K : Type} [Fintype K] [DecidableEq K]
  {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ} {x : X → ℤ}
  {γ : Γ → ℤ} {level : J → PhyslibColdAtoms.Scattering.Level K N} [Fintype ρ] [Fintype X]
  [Fintype Γ] [Fintype J]
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {ω : ℝ}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  {photon : PhyslibColdAtoms.Scattering.Space3} (e : ℓ.InField M γ photon)
  (out : ∀ (f : J), (level f).block ≠ 0)
  (c : (PhyslibColdAtoms.Scattering.LightAtom.whole level ℓ M ω).Beams D₁ B w w' V β Y gM gS)
  {σ ρ₀ ρ' : ℝ} (φ : ℝ) (i j : Fin 2 ⊕ ρ ⊕ PhyslibColdAtoms.Scattering.Dressed X Γ K N ⊕ J) {s : ℝ}
  (hs : s ∈ Set.Ico ρ₀ ρ') (v : PhyslibColdAtoms.Scattering.Space3) :
  ((PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers γ out c σ ρ₀ ρ').split () φ).strength i j s *
      ((PhyslibColdAtoms.Scattering.LightAtom.dipoleLasers γ out c σ ρ₀ ρ').split () φ).profile i j
        v =
    M.wholeRate ℓ.split (φ + A.freq * A.delay) 0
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
- `hs : s ∈ Set.Ico ρ₀ ρ'`

## B. High frequencies

### `PhyslibColdAtoms.Scattering.LightAtom.exists_frequency_dipole_all`

**The same frequency is high enough for all light within `q`** that comes in the fields `F` and `F'`: from there on the virtual photons do as little as we like.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.exists_frequency_dipole_all {K : Type} [Fintype K]
  [DecidableEq K] {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ}
  {x : X → ℤ} {γ : Γ → ℤ} [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J]
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (F F' : PhyslibColdAtoms.Scattering.LightFields) {R z : ℝ} (q : ℝ) (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R)
  (level : J → PhyslibColdAtoms.Scattering.Level K N) (out : ∀ (f : J), (level f).block ≠ 0)
  (hz : 0 < z) (σ ρ₀ ρ' : ℝ) :
  ∃ ω₀,
    ∀ {M : PhyslibColdAtoms.Scattering.FieldModes K} {photon : PhyslibColdAtoms.Scattering.Space3}
      {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)},
      ℓ.InField M γ photon →
        ℓ.mirror = F →
          ℓ.split = F' →
            M.Within photon q →
              ∀ (c : ℓ.Beams D₁ B w w' V β Y gM gS),
                ∀ ω ≥ ω₀,
                  ∃ a v G,
                    ((PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).lasers
                            ⋯).Shaken
                        (M.virtual (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level)) D₁
                        a v G ∧
                      2 * PhyslibColdAtoms.Scattering.farOff a v 0 G σ +
                          4 * PhyslibColdAtoms.Scattering.farOff a v 0 G (ρ' - ρ₀) ≤
                        z
```

Hypotheses:

- `hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R`
- `out : ∀ (f : J), (level f).block ≠ 0`
- `hz : 0 < z`

### `PhyslibColdAtoms.Scattering.LightAtom.InField.exists_frequency_dipole`

**For light with a high enough frequency the virtual photons do as little as we like.** `z` bounds what they add to the errors of the pulses, for any times `σ`, `ρ₀` and `ρ'` that are fixed before.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.InField.exists_frequency_dipole {K : Type} [Fintype K]
  [DecidableEq K] {N : ℕ} {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ X Γ J : Type} {r : ρ → ℤ}
  {x : X → ℤ} {γ : Γ → ℤ} [Fintype ρ] [Fintype X] [Fintype Γ] [Fintype J]
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r (PhyslibColdAtoms.Scattering.dressedRung x)}
  {M : PhyslibColdAtoms.Scattering.FieldModes K} {D₁ : Set PhyslibColdAtoms.Scattering.Space3}
  {B w w' V β Y gM gS : ℝ} {photon : PhyslibColdAtoms.Scattering.Space3} (e : ℓ.InField M γ photon)
  {R z : ℝ} (c : ℓ.Beams D₁ B w w' V β Y gM gS) (hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R)
  (level : J → PhyslibColdAtoms.Scattering.Level K N) (out : ∀ (f : J), (level f).block ≠ 0)
  (hz : 0 < z) (σ ρ₀ ρ' : ℝ) :
  ∃ ω₀,
    ∀ ω ≥ ω₀,
      ∃ a v G,
        ((PhyslibColdAtoms.Scattering.LightAtom.wholeCounter γ level ℓ M ω out).lasers ⋯).Shaken
            (M.virtual (PhyslibColdAtoms.Scattering.LightAtom.atomLevel r x γ level)) D₁ a v G ∧
          2 * PhyslibColdAtoms.Scattering.farOff a v 0 G σ +
              4 * PhyslibColdAtoms.Scattering.farOff a v 0 G (ρ' - ρ₀) ≤
            z
```

Hypotheses:

- `e : ℓ.InField M γ photon`
- `c : ℓ.Beams D₁ B w w' V β Y gM gS`
- `hR : ∀ κ ∈ D₁, ‖κ‖ ≤ R`
- `out : ∀ (f : J), (level f).block ≠ 0`
- `hz : 0 < z`

### `PhyslibColdAtoms.Scattering.LightAtom.Counter.wholeOff`

How far the whole light and further couplings are off, for one atom.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.Counter.wholeOff {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  (w w' V β Y a G b v G' σ T : ℝ) : ℝ
```

Definition:

```lean
noncomputable def wholeOff {A : FlyingAtom} {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ} (ℓ : LightAtom A r m) (w w' V β Y a G b v G' σ T : ℝ) : ℝ := off ℓ w w' V β Y a G + (2 * farOff b v 0 G' σ + 4 * farOff b v 0 G' T)
```

### `PhyslibColdAtoms.Scattering.LightAtom.Counter.wholeOff_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Counter.wholeOff_nonneg
  {A₁ : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ₁ ε₁ : Type} [Fintype ρ₁] [Fintype ε₁]
  {r₁ : ρ₁ → ℤ} {m₁ : ε₁ → Option ℤ} {ℓ₁ : PhyslibColdAtoms.Scattering.LightAtom A₁ r₁ m₁}
  {x₁ : ℓ₁.Counter} {D₁ : Set PhyslibColdAtoms.Scattering.Space3}
  {B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ a₁ G₁ b₁ v₁ G₁' σ : ℝ} (c₁ : ℓ₁.Careful D₁ B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁)
  (f₁ : x₁.Fast D₁ a₁ G₁) {B' : ℝ} {k : PhyslibColdAtoms.Scattering.AtomLasers A₁ (ρ₁ ⊕ ε₁) Unit B'}
  {F : Fin 2 ⊕ ρ₁ ⊕ ε₁ → Fin 2 ⊕ ρ₁ ⊕ ε₁ → ℂ} (S₁ : k.Shaken F D₁ b₁ v₁ G₁') (hσ : 0 ≤ σ) {T : ℝ}
  (hT : 0 ≤ T) :
  0 ≤ PhyslibColdAtoms.Scattering.LightAtom.Counter.wholeOff ℓ₁ w₁ w₁' V₁ β₁ Y₁ a₁ G₁ b₁ v₁ G₁' σ T
```

Hypotheses:

- `c₁ : ℓ₁.Careful D₁ B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁`
- `f₁ : x₁.Fast D₁ a₁ G₁`
- `S₁ : k.Shaken F D₁ b₁ v₁ G₁'`
- `hσ : 0 ≤ σ`
- `hT : 0 ≤ T`

### `PhyslibColdAtoms.Scattering.LightAtom.Counter.near_always`

**The whole light with further couplings is near ideal** for a pair of atoms.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Counter.near_always
  {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ₁ ρ₂ ε₁ ε₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [Fintype ε₁] [Fintype ε₂] [DecidableEq ρ₁] [DecidableEq ρ₂] [DecidableEq ε₁] [DecidableEq ε₂]
  {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {m₁ : ε₁ → Option ℤ} {m₂ : ε₂ → Option ℤ}
  {ℓ₁ : PhyslibColdAtoms.Scattering.LightAtom A₁ r₁ m₁}
  {ℓ₂ : PhyslibColdAtoms.Scattering.LightAtom A₂ r₂ m₂} {x₁ : ℓ₁.Counter} {x₂ : ℓ₂.Counter}
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  {B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ a₁ G₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ a₂ G₂ b₁ v₁ G₁' b₂ v₂ G₂' σ ρ₀ ρ' : ℝ}
  (c₁ : ℓ₁.Careful D₁ B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁) (c₂ : ℓ₂.Careful D₂ B w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂)
  (f₁ : x₁.Fast D₁ a₁ G₁) (f₂ : x₂.Fast D₂ a₂ G₂)
  (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ')
  {F₁ : Fin 2 ⊕ ρ₁ ⊕ ε₁ → Fin 2 ⊕ ρ₁ ⊕ ε₁ → ℂ} {F₂ : Fin 2 ⊕ ρ₂ ⊕ ε₂ → Fin 2 ⊕ ρ₂ ⊕ ε₂ → ℂ}
  (i₁ : ((x₁.lasers ⋯).mirror ()).Apart F₁) (i₁' : ∀ (φ : ℝ), ((x₁.lasers ⋯).split () φ).Apart F₁)
  (i₂ : ((x₂.lasers ⋯).mirror ()).Apart F₂) (i₂' : ∀ (φ : ℝ), ((x₂.lasers ⋯).split () φ).Apart F₂)
  (S₁ : (x₁.lasers ⋯).Shaken F₁ D₁ b₁ v₁ G₁') (S₂ : (x₂.lasers ⋯).Shaken F₂ D₂ b₂ v₂ G₂')
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (hD : ∀ κ ∈ D, WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) :
  ((x₁.lasers ⋯).always F₁ σ ρ₀ ρ' ⋯ i₁ i₁').Near ((x₂.lasers ⋯).always F₂ σ ρ₀ ρ' ⋯ i₂ i₂') D σ ρ₀
    ρ'
    (PhyslibColdAtoms.Scattering.LightAtom.Counter.wholeOff ℓ₁ w₁ w₁' V₁ β₁ Y₁ a₁ G₁ b₁ v₁ G₁' σ
        (ρ' - ρ₀) +
      PhyslibColdAtoms.Scattering.LightAtom.Counter.wholeOff ℓ₂ w₂ w₂' V₂ β₂ Y₂ a₂ G₂ b₂ v₂ G₂' σ
        (ρ' - ρ₀))
```

Hypotheses:

- `c₁ : ℓ₁.Careful D₁ B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁`
- `c₂ : ℓ₂.Careful D₂ B w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂`
- `f₁ : x₁.Fast D₁ a₁ G₁`
- `f₂ : x₂.Fast D₂ a₂ G₂`
- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `i₁ : ((x₁.lasers ⋯).mirror ()).Apart F₁`
- `i₁' : ∀ (φ : ℝ), ((x₁.lasers ⋯).split () φ).Apart F₁`
- `i₂ : ((x₂.lasers ⋯).mirror ()).Apart F₂`
- `i₂' : ∀ (φ : ℝ), ((x₂.lasers ⋯).split () φ).Apart F₂`
- `S₁ : (x₁.lasers ⋯).Shaken F₁ D₁ b₁ v₁ G₁'`
- `S₂ : (x₂.lasers ⋯).Shaken F₂ D₂ b₂ v₂ G₂'`
- `hD : ∀ κ ∈ D, WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂`

## C. Two atoms that collide

### `PhyslibColdAtoms.Scattering.SixTail.dipole_trials_two_gaussian_chsh_square`

**Two Gaussian atoms reach `S > 2√2 - δ - ε - C' g/l` without the rotating-wave approximation.** The atoms are those of `whole_light_trials_two_gaussian_chsh_square` with further couplings `F₁` and `F₂` that act during the whole times `[0, σ]` and `[ρ₀, ρ']` around the two pulses. For the steps with virtual photons, `FieldModes.virtual`,
the lasers are then the whole electric dipole coupling to the beams and to the modes of the field.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.dipole_trials_two_gaussian_chsh_square
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R κ₀ : ℝ}
  (H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀) (h0 : L.outerSin 0 ≠ 0)
  (ha : L.scatteringLength ≠ 0) {«δ» : ℝ} (hδ : 0 < «δ») (hδ' : «δ» ≤ 1 / 5) :
  ∃ ε₀ > 0,
    ∃ k₀ > 0,
      ∀ k ∈ Set.Ioo 0 k₀,
        ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
          (q₁ q₂ x₁ x₂ : PhyslibColdAtoms.Scattering.Space3)
          (n₀ n n' : ↑PhyslibColdAtoms.Scattering.Direction) {w : ℝ},
          0 < w →
            2 * w < ‖k • ↑n' - k • ↑n‖ →
              M.μ₂ • q₁ - M.μ₁ • q₂ = k • ↑n₀ →
                w < ‖k • ↑n - k • ↑n₀‖ →
                  w < ‖k • ↑n' - k • ↑n₀‖ →
                    (x₁ ≠ x₂ → w < k) →
                      ∃ C',
                        0 ≤ C' ∧
                          ∃ D₀ > 0,
                            ∃ l₀ > 0,
                              ∀ {l : ℝ} (hl : 0 < l),
                                l₀ < l →
                                  ∀ (E : PhyslibColdAtoms.Scattering.PulseErrors),
                                    E.cost (M.ħ * ‖k • ↑n' - k • ↑n‖ * w / M.total) ≤ ε₀ →
                                      E.mismatch ^ 2 ≤ ε₀ →
                                        ∀ (χ : ℝ) {r₀ : ℝ},
                                          0 < r₀ →
                                            ∀ (T₁ T₂ : ℝ),
                                              |T₁ - T₂| < D₀ →
                                                ∃ η₀ > 0,
                                                  ∀ η ∈ Set.Ioo 0 η₀,
                                                    ∃ α,
                                                      ∀ ε > 0,
                                                        ∀ g ≥ 0,
                                                          ∀
                                                            (B :
                                                              PhyslibColdAtoms.Scattering.BraggBeams),
                                                            (B.sequence M).Fits E χ (q₁ + q₂)
                                                                (k • ↑n) (k • ↑n')
                                                                (Metric.ball (q₁ + q₂) w) r₀ →
                                                              ∀ {ρ₁ ρ₂ ε₁ ε₂ : Type}
                                                                [inst : Fintype ρ₁]
                                                                [inst_1 : Fintype ρ₂]
                                                                [inst_2 : Fintype ε₁], ⋯
```

Hypotheses:

- `H : PhyslibColdAtoms.Scattering.SixTail L D R κ₀`
- `h0 : L.outerSin 0 ≠ 0`
- `ha : L.scatteringLength ≠ 0`
- `hδ : 0 < «δ»`
- `hδ' : «δ» ≤ 1 / 5`

## D. Such light exists

### `PhyslibColdAtoms.Scattering.exists_dipole_beams`

**Light that is good enough without any rotating-wave approximation exists**, for any `ε > 0`. The first part is that of `exists_light_beams`. The atoms may have any finite number of further levels. Then from some frequency on the light is off by at most `ε` with its whole electric field and with all virtual
photons in the modes `M₁` and `M₂`: `LightAtom.InField.dipole_mirror` and `LightAtom.InField.dipole_split` give the lasers of these atoms. The times `σ`, `ρ₀` and `ρ'` may be as long as we like.

```lean
theorem PhyslibColdAtoms.Scattering.exists_dipole_beams {ε : ℝ} (hε : 0 < ε) :
  ∃ θ₀ > 0,
    ∀ (M : PhyslibColdAtoms.Scattering.TwoMasses) (P₀ : PhyslibColdAtoms.Scattering.Space3)
      {p p' : PhyslibColdAtoms.Scattering.Space3} {w : ℝ},
      p ≠ p' →
        0 < w →
          w ≤ θ₀ * ‖p' - p‖ →
            ∃ E,
              E.cost (M.ħ * ‖p' - p‖ * w / M.total) ≤ ε ∧
                E.mismatch ^ 2 ≤ ε ∧
                  ∀ {r₀ : ℝ},
                    0 < r₀ →
                      ∀ (η : ℝ) (photon₁ photon₂ : PhyslibColdAtoms.Scattering.Space3)
                        (red₁ red₂ : Bool) {K₁ K₂ : Type} [inst : Fintype K₁] [inst_1 : Fintype K₂]
                        [inst_2 : DecidableEq K₁] [inst_3 : DecidableEq K₂]
                        (M₁ : PhyslibColdAtoms.Scattering.FieldModes K₁)
                        (M₂ : PhyslibColdAtoms.Scattering.FieldModes K₂),
                        ∃ B,
                          B.IsGaussian M P₀ p p' ∧
                            B.Uniform ∧
                              (B.sequence M).Fits E 0 P₀ p p' (Metric.ball P₀ w) r₀ ∧
                                ∀ (T₁ T₂ σ ρ₀ ρ' : ℝ) {ρ₁ ρ₂ X₁ X₂ Γ₁ Γ₂ J₁ J₂ : Type}
                                  [inst_4 : Fintype ρ₁] [inst_5 : Fintype ρ₂] [inst_6 : Fintype X₁]
                                  [inst_7 : Fintype X₂] [inst_8 : Fintype Γ₁] [inst_9 : Fintype Γ₂]
                                  [inst_10 : Fintype J₁] [inst_11 : Fintype J₂] {r₁ : ρ₁ → ℤ}
                                  {r₂ : ρ₂ → ℤ} {x₁ : X₁ → ℤ} {x₂ : X₂ → ℤ} {γ₁ : Γ₁ → ℤ}
                                  {γ₂ : Γ₂ → ℤ} (N₁ N₂ : ℕ)
                                  (level₁ : J₁ → PhyslibColdAtoms.Scattering.Level K₁ N₁)
                                  (level₂ : J₂ → PhyslibColdAtoms.Scattering.Level K₂ N₂)
                                  (out₁ : ∀ (f : J₁), (level₁ f).block ≠ 0)
                                  (out₂ : ∀ (f : J₂), (level₂ f).block ≠ 0),
                                  (PhyslibColdAtoms.Scattering.Rungs r₁ fun b => some (x₁ b)) →
                                    (PhyslibColdAtoms.Scattering.Rungs r₂ fun b => some (x₂ b)) → ⋯
```

Hypotheses:

- `hε : 0 < ε`
