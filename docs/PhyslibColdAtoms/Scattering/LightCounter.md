# The part of the light that turns against the atom

Module `PhyslibColdAtoms.Scattering.LightCounter`, source [`PhyslibColdAtoms/Scattering/LightCounter.lean`](../../../PhyslibColdAtoms/Scattering/LightCounter.lean).

## Overview

A beam of light with the electric field `cos(kx - ωs)` acts on an atom in two ways: it lifts the atom while the atom takes up the momentum `ħk`, near the resonance, and it lifts the atom while the atom gives this momentum to the beam, which is off by about `2ω`. The
rotating-wave approximation leaves the second one out. In the frame that turns with the light it joins states whose energies are at least `G` apart, with `G` about `2ω`. This file takes these couplings into account, for all states of the atom, and shows that they do
little for a large `G`.

## Key results

* `LightAtom.Counter` : these couplings, for the mirror pulse and the splitting pulse. `LightAtom.Counter.Fast` : what the bounds need of them.
* `LightAtom.Counter.lasers` : the lasers of the atom with them.
* `LightAtom.Counter.ideal`, `LightAtom.Counter.near` : **both pulses are still near ideal**, up to `LightAtom.Counter.off`.
* `LightAtom.Counter.uniform` : their profiles are uniformly continuous when the beams are.
* `SixTail.whole_light_trials_two_gaussian_chsh_square` : **two Gaussian atoms in the whole light reach `S > 2√2 - δ - ε - C' g/l`**.

## Hypotheses

Those of `LightAtom`, with a finite number of states.

## A. How fast light changes an atom

### `PhyslibColdAtoms.Scattering.norm_light_turnRate_le`

**The light changes an atom at most at the rate `2w + a`.** `w` bounds the couplings of the light, and `a` what else goes on among the states in `ε`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_light_turnRate_le {ρ ε : Type} [Fintype ρ] [Fintype ε] {r : ρ → ℤ}
  {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ₁ φ₂ : ℝ}
  {E : Fin 2 ⊕ ρ → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {Q : PhyslibColdAtoms.Scattering.Lasers ε PhyslibColdAtoms.Scattering.Space3} {T s₀ : ℝ}
  {h : PhyslibColdAtoms.Scattering.Space3 → ℝ} (R : PhyslibColdAtoms.Scattering.Rungs r m) {w a : ℝ}
  (w0 : 0 ≤ w)
  (hQ :
    ∀ (s : ℝ) (v : PhyslibColdAtoms.Scattering.Space3) (x : ε → ℂ),
      ‖PhyslibColdAtoms.Scattering.vec
            (PhyslibColdAtoms.Scattering.through (fun e e' => Q.strength e e' s * Q.profile e e' v)
              x)‖ ≤
        a * ‖PhyslibColdAtoms.Scattering.vec x‖)
  {u : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3}
  {κ : PhyslibColdAtoms.Scattering.Space3} {s : ℝ} (hs : s ∈ Set.Ico s₀ (s₀ + T))
  (field : (F.w₁ + F.w₂) / 2 * |F.shape (s - s₀)| * |h (u κ)| ≤ w) (a0 : 0 ≤ a)
  (x : EuclideanSpace ℂ (Fin 2 ⊕ ρ ⊕ ε)) :
  ‖(PhyslibColdAtoms.Scattering.lightLasers F φ₁ φ₂ E Q r m T s₀ h).turnRate u s κ x‖ ≤
    (2 * w + a) * ‖x‖
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Rungs r m`
- `w0 : 0 ≤ w`
- `hQ : ∀ (s : ℝ) (v : PhyslibColdAtoms.Scattering.Space3) (x : ε → ℂ), ‖PhyslibColdAtoms.Scattering.vec (PhyslibColdAtoms.Scattering.through (fun e e' => Q.strength e e' s * Q.profile e e' v) x)‖ ≤ a * ‖PhyslibColdAtoms.Scattering.vec x‖`
- `hs : s ∈ Set.Ico s₀ (s₀ + T)`
- `field : (F.w₁ + F.w₂) / 2 * |F.shape (s - s₀)| * |h (u κ)| ≤ w`
- `a0 : 0 ≤ a`

## B. The atom

### `PhyslibColdAtoms.Scattering.LightAtom.mirrorLight`

The lasers of the mirror pulse, without the part that turns against the atom.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.mirrorLight {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m) :
  PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ ⊕ ε) PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def mirrorLight (ℓ : LightAtom A r m) : Lasers (Fin 2 ⊕ (ρ ⊕ ε)) Space3 := lightLasers ℓ.mirror A.χ 0 (A.rungEnergy r) ℓ.around r m A.mirror.duration 0 fun v => √(A.mirrorProfile v)
```

### `PhyslibColdAtoms.Scattering.LightAtom.splitLight`

The lasers of the splitting pulse, without the part that turns against the atom.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.splitLight {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  (φ : ℝ) : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ ⊕ ε) PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def splitLight (ℓ : LightAtom A r m) (φ : ℝ) : Lasers (Fin 2 ⊕ (ρ ⊕ ε)) Space3 :=
  lightLasers ℓ.split (φ + A.freq * A.delay) 0 (A.rungEnergy r) (ℓ.around' φ) r m A.split.duration (A.mirror.duration + A.delay) fun v => √(A.splitProfile v)
```

### `PhyslibColdAtoms.Scattering.LightAtom.Counter`

**The part of the light that turns against the atom**: its couplings between all states of the atom, in the mirror pulse and in the splitting pulse with the laser phase `φ`. They join other pairs of states than the rest of the light does.

```lean
structure PhyslibColdAtoms.Scattering.LightAtom.Counter {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m) :
  Type
```

Definition:

```lean
structure Counter (ℓ : LightAtom A r m) where
  mirror : Fin 2 ⊕ (ρ ⊕ ε) → Fin 2 ⊕ (ρ ⊕ ε) → ℂ
  split : ℝ → Fin 2 ⊕ (ρ ⊕ ε) → Fin 2 ⊕ (ρ ⊕ ε) → ℂ
  mirror_apart : ℓ.mirrorLight.Apart mirror
  split_apart : ∀ φ, (ℓ.splitLight φ).Apart (split φ)
```

### `PhyslibColdAtoms.Scattering.LightAtom.Counter.Fast`

**What the bounds need**, for momenta in `D₁`: the couplings of each state are at most those of the two beams, the states that they join have energies at least `G` apart, and the states in `ε` change among each other at most at the rate `a`.

```lean
structure PhyslibColdAtoms.Scattering.LightAtom.Counter.Fast {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  [Fintype ρ] [Fintype ε] (x : ℓ.Counter) (D₁ : Set PhyslibColdAtoms.Scattering.Space3) (a G : ℝ) :
  Prop
```

Definition:

```lean
structure Fast (x : ℓ.Counter) (D₁ : Set Space3) (a G : ℝ) : Prop where
  mirror_row : ∀ i, ∑ j, ‖x.mirror i j‖ ≤ ℓ.mirror.w₁ + ℓ.mirror.w₂
  split_row : ∀ φ i, ∑ j, ‖x.split φ i j‖ ≤ ℓ.split.w₁ + ℓ.split.w₂
  mirror_gap : ∀ κ ∈ D₁, ∀ i j, x.mirror i j ≠ 0 → G ≤ |allEnergies (A.rungEnergy r) ℓ.around.energy i κ - allEnergies (A.rungEnergy r) ℓ.around.energy j κ|
  split_gap : ∀ φ, ∀ κ ∈ D₁, ∀ i j, x.split φ i j ≠ 0 → G ≤ |allEnergies (A.rungEnergy r) ℓ.around.energy i κ - allEnergies (A.rungEnergy r) ℓ.around.energy j κ|
  around_le : ∀ s v y, ‖vec (through (fun e e' => ℓ.around.strength e e' s * ℓ.around.profile e e' v) y)‖ ≤ a * ‖vec y‖
  around'_le : ∀ φ s v y, ‖vec (through (fun e e' => (ℓ.around' φ).strength e e' s * (ℓ.around' φ).profile e e' v) y)‖ ≤ a * ‖vec y‖
  a_nonneg : 0 ≤ a
  G_pos : 0 < G
```

### `PhyslibColdAtoms.Scattering.LightAtom.Counter.lasers`

**The lasers of the atom with all of the light.**

```lean
def PhyslibColdAtoms.Scattering.LightAtom.Counter.lasers {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  [Fintype ρ] [Fintype ε] (x : ℓ.Counter) {D₁ : Set PhyslibColdAtoms.Scattering.Space3}
  {B w w' V β Y gM gS : ℝ} (c : ℓ.Beams D₁ B w w' V β Y gM gS) :
  PhyslibColdAtoms.Scattering.AtomLasers A (ρ ⊕ ε) Unit (max 1 B)
```

Definition:

```lean
noncomputable def lasers (c : ℓ.Beams D₁ B w w' V β Y gM gS) : AtomLasers A (ρ ⊕ ε) Unit (max 1 B) where
  energy := c.lasers.energy
  continuous_energy := c.lasers.continuous_energy
  energy_two := c.lasers.energy_two
  mirror _ := ℓ.mirrorLight.withFar x.mirror (fun s => ℓ.mirror.shape s / 2) 0 A.mirror.duration fun v => √(A.mirrorProfile v)
  split _ φ := (ℓ.splitLight φ).withFar (x.split φ) (fun s => ℓ.split.shape s / 2) (A.mirror.duration + A.delay) A.split.duration fun v => √(A.splitProfile v)
  mirror_energy _ := c.lasers.mirror_energy ()
  split_energy _ φ := c.lasers.split_energy () φ
  one _ φ := by
    obtain ⟨M, h₁, h₂⟩ := c.lasers.one () φ
    have root : ∀ {g : ℝ}, g ≤ B → |√g| ≤ max 1 B := fun {g} hg => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_iff.2 ⟨le_max_of_le_left zero_le_one, (hg.trans (le_max_right 1 B)).trans ?_⟩
      nlinarith [le_max_left 1 B]
    obtain ⟨M₁, q₁⟩ := x.mirror_apart.oneAtom (p := fun s => ℓ.mirror.shape s / 2) (s₀ := 0) (T := A.mirror.duration) (h := fun v => √(A.mirrorProfile v)) h₁ (ℓ.mirror.continuous_shape.div_const 2) A.continuous_mirrorProfile.sqrt fun v => root (c.mirror_le _)
    obtain ⟨M₂, q₂⟩ := (x.split_apart φ).oneAtom (p := fun s => ℓ.split.shape s / 2) (s₀ := A.mirror.duration + A.delay) (T := A.split.duration) (h := fun v => √(A.splitProfile v)) h₂ (ℓ.split.continuous_shape.div_const 2) A.continuous_splitProfile.sqrt fun v => root (c.split_le _)
    exact ⟨max M₁ M₂, ⟨⟨q₁.regular.mono (le_max_left _ _) le_rfl, q₁.nonneg.trans (le_max_left _ _), q₁.hermitian, q₁.switched⟩, q₁.bound, q₁.diag⟩,
      ⟨⟨q₂.regular.mono (le_max_right _ _) le_rfl, q₂.nonneg.trans (le_max_right _ _), q₂.hermitian, q₂.switched⟩, q₂.bound, q₂.diag⟩⟩
  turn := c.lasers.turn
  norm_turn := c.lasers.norm_turn
```

### `PhyslibColdAtoms.Scattering.LightAtom.Counter.off`

**How far the two pulses are off**, with the part of the light that turns against the atom.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.Counter.off {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  (w w' V β Y a G : ℝ) : ℝ
```

Definition:

```lean
noncomputable def off (w w' V β Y a G : ℝ) : ℝ := ℓ.off w w' V β Y + (2 * farOff (2 * w + a) w w' G A.mirror.duration + 4 * farOff (2 * w + a) w w' G A.split.duration)
```

### `PhyslibColdAtoms.Scattering.LightAtom.Counter.farOff_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Counter.farOff_nonneg
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m} [Fintype ρ] [Fintype ε] {x : ℓ.Counter}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS a G : ℝ}
  (c : ℓ.Careful D₁ B w w' V β Y gM gS) (f : x.Fast D₁ a G) {T : ℝ} (T0 : 0 ≤ T) :
  0 ≤ PhyslibColdAtoms.Scattering.farOff (2 * w + a) w w' G T
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V β Y gM gS`
- `f : x.Fast D₁ a G`
- `T0 : 0 ≤ T`

### `PhyslibColdAtoms.Scattering.LightAtom.Counter.ideal`

**Both pulses of the whole light are near ideal.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Counter.ideal {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  [Fintype ρ] [Fintype ε] [DecidableEq ρ] [DecidableEq ε] {x : ℓ.Counter}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS a G : ℝ}
  (c : ℓ.Careful D₁ B w w' V β Y gM gS) (f : x.Fast D₁ a G) {σ ρ₀ ρ' : ℝ}
  (h : A.mirror.duration ≤ σ) (h0 : ρ₀ ≤ A.mirror.duration + A.delay)
  (h1 : A.mirror.duration + A.delay + A.split.duration ≤ ρ') :
  (x.lasers ⋯).Ideal D₁ σ ρ₀ ρ'
    (PhyslibColdAtoms.Scattering.lightOff w w' |ℓ.mirror.D| (V + 5 * A.recoil + β) A.recoil
          A.mirror.duration +
        Y +
      PhyslibColdAtoms.Scattering.farOff (2 * w + a) w w' G A.mirror.duration)
    (PhyslibColdAtoms.Scattering.lightOff w w' |ℓ.mirror.D| (V + 5 * A.recoil + β) A.recoil
          A.split.duration +
        Y +
      PhyslibColdAtoms.Scattering.farOff (2 * w + a) w w' G A.split.duration)
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V β Y gM gS`
- `f : x.Fast D₁ a G`
- `h : A.mirror.duration ≤ σ`
- `h0 : ρ₀ ≤ A.mirror.duration + A.delay`
- `h1 : A.mirror.duration + A.delay + A.split.duration ≤ ρ'`

### `PhyslibColdAtoms.Scattering.LightAtom.Counter.off_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Counter.off_nonneg
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m} [Fintype ρ] [Fintype ε] {x : ℓ.Counter}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS a G : ℝ}
  (c : ℓ.Careful D₁ B w w' V β Y gM gS) (f : x.Fast D₁ a G) :
  0 ≤ PhyslibColdAtoms.Scattering.LightAtom.Counter.off ℓ w w' V β Y a G
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V β Y gM gS`
- `f : x.Fast D₁ a G`

### `PhyslibColdAtoms.Scattering.LightAtom.Counter.near`

**The whole light on a pair of atoms is near ideal.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Counter.near {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ρ₂ ε₁ ε₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype ε₁] [Fintype ε₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] [DecidableEq ε₁] [DecidableEq ε₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}
  {m₁ : ε₁ → Option ℤ} {m₂ : ε₂ → Option ℤ} {ℓ₁ : PhyslibColdAtoms.Scattering.LightAtom A₁ r₁ m₁}
  {ℓ₂ : PhyslibColdAtoms.Scattering.LightAtom A₂ r₂ m₂} {x₁ : ℓ₁.Counter} {x₂ : ℓ₂.Counter}
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  {B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ a₁ G₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ a₂ G₂ σ ρ₀ ρ' : ℝ}
  (c₁ : ℓ₁.Careful D₁ B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁) (c₂ : ℓ₂.Careful D₂ B w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂)
  (f₁ : x₁.Fast D₁ a₁ G₁) (f₂ : x₂.Fast D₂ a₂ G₂)
  (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ')
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (hD : ∀ κ ∈ D, WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) :
  (x₁.lasers ⋯).Near (x₂.lasers ⋯) D σ ρ₀ ρ'
    (PhyslibColdAtoms.Scattering.LightAtom.Counter.off ℓ₁ w₁ w₁' V₁ β₁ Y₁ a₁ G₁ +
      PhyslibColdAtoms.Scattering.LightAtom.Counter.off ℓ₂ w₂ w₂' V₂ β₂ Y₂ a₂ G₂)
```

Hypotheses:

- `c₁ : ℓ₁.Careful D₁ B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁`
- `c₂ : ℓ₂.Careful D₂ B w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂`
- `f₁ : x₁.Fast D₁ a₁ G₁`
- `f₂ : x₂.Fast D₂ a₂ G₂`
- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `hD : ∀ κ ∈ D, WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂`

### `PhyslibColdAtoms.Scattering.LightAtom.Counter.uniform`

**The whole light has uniformly continuous profiles** when the beams do.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Counter.uniform {A₁ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ε₁ : Type} [Fintype ρ₁] [Fintype ε₁] [DecidableEq ρ₁] [DecidableEq ε₁] {r₁ : ρ₁ → ℤ}
  {m₁ : ε₁ → Option ℤ} {ℓ₁ : PhyslibColdAtoms.Scattering.LightAtom A₁ r₁ m₁} {x₁ : ℓ₁.Counter}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ : ℝ}
  (c : ℓ₁.Beams D₁ B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁) (h : ℓ₁.Even) : (x₁.lasers c).Uniform ()
```

Hypotheses:

- `c : ℓ₁.Beams D₁ B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁`
- `h : ℓ₁.Even`

## C. Two atoms that collide

### `PhyslibColdAtoms.Scattering.SixTail.whole_light_trials_two_gaussian_chsh_square`

**Two Gaussian atoms with excited states reach `S > 2√2 - δ - ε - C' g/l` in the whole light of the beams**, without the rotating-wave approximation for the beams. `y₁` and `y₂` are the parts of the light that turn against the atoms. They join states whose energies are at least `G₁` or `G₂`
apart, which is about twice the frequency of the light. The pulses are off by `LightAtom.Counter.off`, which is that of `LightAtom` and a further part that falls like `1/G`. All else is as in `light_trials_two_gaussian_chsh_square`: excited states that go on to others, a force between the
atoms of a pair, and several pairs in each trial.

```lean
theorem PhyslibColdAtoms.Scattering.SixTail.whole_light_trials_two_gaussian_chsh_square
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
