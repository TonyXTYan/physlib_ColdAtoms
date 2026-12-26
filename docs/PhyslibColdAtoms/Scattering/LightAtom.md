# A flying atom with an excited state, in beams of light

Module `PhyslibColdAtoms.Scattering.LightAtom`, source [`PhyslibColdAtoms/Scattering/LightAtom.lean`](../../../PhyslibColdAtoms/Scattering/LightAtom.lean).

## Overview

An atom flies through a mirror pulse and a splitting pulse. Each pulse is made of two beams of light that couple the atom to an excited state, in each momentum state. Long after the collision each part of the atom is at a known place in
the beams, where a pulse of light is almost an ideal pulse. So the lasers of the atom are near ideal.

## Key results

* `LightAtom` : the atom and its beams.
* `LightAtom.lasers` : its lasers, `LightAtom.near_mirror`, `LightAtom.near_split` : they act on each part of the atom almost as ideal pulses do.
* `LightAtom.near` : **the lasers of a pair of such atoms are near ideal.**

## Hypotheses

Those of `LightPulse`. The mass is that of a slow atom, and the beams don't change during the time in which the light passes the atom.

## A. One pulse

### `PhyslibColdAtoms.Scattering.continuous_beamMatrix`

The amplitudes of an ideal pulse are continuous at all times.

```lean
theorem PhyslibColdAtoms.Scattering.continuous_beamMatrix {ρ : Type}
  {E : Fin 2 ⊕ ρ → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {P : PhyslibQuantumMechanics.Bragg.PulseShape} {g : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (E i)) (cg : Continuous g)
  (g0 : ∀ (v : PhyslibColdAtoms.Scattering.Space3), 0 ≤ g v)
  {u : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3} (cu : Continuous u)
  (s₀ φ : ℝ) (κ : PhyslibColdAtoms.Scattering.Space3) (i j : Fin 2) :
  Continuous fun s =>
    PhyslibColdAtoms.Scattering.beamMatrix (fun a => E (Sum.inl a)) P s₀ g0 φ u s κ i j
```

Hypotheses:

- `cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (E i)`
- `cg : Continuous g`
- `g0 : ∀ (v : PhyslibColdAtoms.Scattering.Space3), 0 ≤ g v`
- `cu : Continuous u`

### `PhyslibColdAtoms.Scattering.step_eq_hop`

The step from one state to the other, as a step on the ladder.

```lean
theorem PhyslibColdAtoms.Scattering.step_eq_hop (φ : ℝ) (i k : Fin 2) :
  !![0, PhyslibQuantumMechanics.Bragg.ph (-φ); PhyslibQuantumMechanics.Bragg.ph φ, 0] i k =
    PhyslibColdAtoms.Scattering.hop φ (![0, 1] i) (![0, 1] k)
```

### `PhyslibColdAtoms.Scattering.light_nearIdeal`

**A pulse of light acts on an atom at a known place almost as an ideal pulse.** `g` is the profile of the pulse, so the fields have the profile `√g`. For momenta in `D₁` the light shift differs from that at the strength `g₀` by at most `Y`.

```lean
theorem PhyslibColdAtoms.Scattering.light_nearIdeal {ρ ε : Type} [Fintype ρ] [Fintype ε] [DecidableEq ρ]
  [DecidableEq ε] {r : ρ → ℤ} {m : ε → ℤ} {F : PhyslibColdAtoms.Scattering.LightFields}
  {E : Fin 2 ⊕ ρ → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {E' : ε → PhyslibColdAtoms.Scattering.Space3 → ℝ} {P : PhyslibQuantumMechanics.Bragg.PulseShape}
  {g : PhyslibColdAtoms.Scattering.Space3 → ℝ} (R : PhyslibColdAtoms.Scattering.Rungs r m)
  (cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (E i)) (cE' : ∀ (e : ε), Continuous (E' e))
  (cg : Continuous g) (g0 : ∀ (v : PhyslibColdAtoms.Scattering.Space3), 0 ≤ g v) {B : ℝ}
  (hB : ∀ (v : PhyslibColdAtoms.Scattering.Space3), g v ≤ B)
  (hP : ∀ (s : ℝ), P.strength s = F.w₁ * F.w₂ * F.shape s ^ 2 / (2 * F.D))
  {u : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3} (cu : Continuous u)
  {φ s₀ σ₀ σ₁ : ℝ} (h0 : σ₀ ≤ s₀) (h1 : s₀ + P.duration ≤ σ₁)
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {w w' ν G g₀ Y : ℝ}
  (field : ∀ s ∈ Set.Icc 0 P.duration, (F.w₁ + F.w₂) / 2 * |F.shape s| * √B ≤ w)
  (slope : ∀ s ∈ Set.Icc 0 P.duration, (F.w₁ + F.w₂) / 2 * |F.slope s| * √B ≤ w') (hG : 0 < G)
  (gap :
    ∀ κ ∈ D₁,
      ∀ (j : ρ) (b : Fin 2),
        r j = ![0, 1] b + 1 ∨ ![0, 1] b = r j + 1 → G ≤ |E (Sum.inr j) κ - E (Sum.inl b) κ|)
  (ν0 : 0 ≤ ν)
  (drift :
    ∀ κ ∈ D₁,
      ∀ (e : ε) (i : Fin 2 ⊕ ρ) (n : ℤ),
        PhyslibColdAtoms.Scattering.rungs r i = n →
          -1 ≤ n → n ≤ 2 → n = m e ∨ n = m e + 1 → |E' e κ - E i κ + F.D| ≤ ν)
  (shift :
    ∀ κ ∈ D₁,
      |F.lightShift s₀ (s₀ + P.duration) (g (u κ)) - F.lightShift s₀ (s₀ + P.duration) g₀| ≤ Y)
  (b : Fin 2) :
  PhyslibColdAtoms.Scattering.NearIdeal
    (PhyslibColdAtoms.Scattering.lightLasers F φ 0 E E' r m P.duration s₀ fun v => √(g v))
    (PhyslibColdAtoms.Scattering.beamMatrix (fun a => E (Sum.inl a)) P s₀ g0 φ u) u σ₀ σ₁ D₁ b
    (PhyslibQuantumMechanics.Bragg.ph (-F.lightShift s₀ (s₀ + P.duration) g₀))
    (PhyslibColdAtoms.Scattering.lightOff w w' F.D ν G P.duration + Y)
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Rungs r m`
- `cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (E i)`
- `cE' : ∀ (e : ε), Continuous (E' e)`
- `cg : Continuous g`
- `g0 : ∀ (v : PhyslibColdAtoms.Scattering.Space3), 0 ≤ g v`
- `hB : ∀ (v : PhyslibColdAtoms.Scattering.Space3), g v ≤ B`
- `hP : ∀ (s : ℝ), P.strength s = F.w₁ * F.w₂ * F.shape s ^ 2 / (2 * F.D)`
- `cu : Continuous u`
- `h0 : σ₀ ≤ s₀`
- `h1 : s₀ + P.duration ≤ σ₁`
- `field : ∀ s ∈ Set.Icc 0 P.duration, (F.w₁ + F.w₂) / 2 * |F.shape s| * √B ≤ w`
- `slope : ∀ s ∈ Set.Icc 0 P.duration, (F.w₁ + F.w₂) / 2 * |F.slope s| * √B ≤ w'`
- `hG : 0 < G`
- `gap : ∀ κ ∈ D₁, ∀ (j : ρ) (b : Fin 2), r j = ![0, 1] b + 1 ∨ ![0, 1] b = r j + 1 → G ≤ |E (Sum.inr j) κ - E (Sum.inl b) κ|`
- `ν0 : 0 ≤ ν`
- `drift : ∀ κ ∈ D₁, ∀ (e : ε) (i : Fin 2 ⊕ ρ) (n : ℤ), PhyslibColdAtoms.Scattering.rungs r i = n → -1 ≤ n → n ≤ 2 → n = m e ∨ n = m e + 1 → |E' e κ - E i κ + F.D| ≤ ν`
- `shift : ∀ κ ∈ D₁, |F.lightShift s₀ (s₀ + P.duration) (g (u κ)) - F.lightShift s₀ (s₀ + P.duration) g₀| ≤ Y`

## B. The atom

### `PhyslibColdAtoms.Scattering.LightAtom`

**A flying atom with an excited state.** The mirror pulse and the splitting pulse are made of two beams each, with the same detuning `D` above the resonance. The first beam gives the atom the momentum `photon` on the way to the excited state, and the
second one takes it back so that the momentum of the ladder is left.

```lean
structure PhyslibColdAtoms.Scattering.LightAtom {ρ ε : Type} (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (r : ρ → ℤ) (m : ε → ℤ) : Type
```

Definition:

```lean
structure LightAtom (A : FlyingAtom) (r : ρ → ℤ) (m : ε → ℤ) where
  photon : Space3
  mirror : LightFields
  split : LightFields
  same : split.D = mirror.D
  rungs : Rungs r m
  mirror_eq : ∀ s, A.mirror.strength s = mirror.w₁ * mirror.w₂ * mirror.shape s ^ 2 / (2 * mirror.D)
  split_eq : ∀ s, A.split.strength s = split.w₁ * split.w₂ * split.shape s ^ 2 / (2 * split.D)
```

### `PhyslibColdAtoms.Scattering.LightAtom.up`

The energies of the excited states over `ħ`, in the frame that turns with the light: the kinetic energy with the momentum of the photon, less the detuning.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.up {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  (e : ε) (κ : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def up (e : ε) (κ : Space3) : ℝ := A.c * ‖κ + A.p + (m e : ℝ) • (A.p' - A.p) + ℓ.photon‖ ^ 2 - m e * A.freq - ℓ.mirror.D
```

### `PhyslibColdAtoms.Scattering.LightAtom.continuous_up`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.continuous_up {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  (e : ε) : Continuous (ℓ.up e)
```

### `PhyslibColdAtoms.Scattering.LightAtom.up_eq`

The change of the detuning with the motion of the atom and its recoil.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.up_eq {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  (e : ε) (κ : PhyslibColdAtoms.Scattering.Space3) :
  ℓ.up e κ =
    A.energy 0 κ - ↑(m e) * A.detuning κ + ↑(m e) * (↑(m e) - 1) * A.recoil +
        A.c * (2 * inner ℝ (κ + A.p + ↑(m e) • (A.p' - A.p)) ℓ.photon + ‖ℓ.photon‖ ^ 2) -
      ℓ.mirror.D
```

### `PhyslibColdAtoms.Scattering.LightAtom.Beams`

**What the bounds need of the beams**, for momenta in `D₁`: relative strengths of at most `B`, couplings of at most `w` with slopes of at most `w'`, a Doppler shift and recoil of the light of at most `V`, and light shifts that are the
same at all places up to `Y`. `gM` and `gS` are the strengths of the pulses for the common light shift.

```lean
structure PhyslibColdAtoms.Scattering.LightAtom.Beams {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  (D₁ : Set PhyslibColdAtoms.Scattering.Space3) (B w w' V Y gM gS : ℝ) : Prop
```

Definition:

```lean
structure Beams (D₁ : Set Space3) (B w w' V Y gM gS : ℝ) : Prop where
  mirror_le : ∀ κ, A.mirrorBeam.strength κ ≤ B
  split_le : ∀ κ, A.splitBeam.strength κ ≤ B
  mirror_field : ∀ s ∈ Icc 0 A.mirror.duration, (ℓ.mirror.w₁ + ℓ.mirror.w₂) / 2 * |ℓ.mirror.shape s| * √B ≤ w
  mirror_slope : ∀ s ∈ Icc 0 A.mirror.duration, (ℓ.mirror.w₁ + ℓ.mirror.w₂) / 2 * |ℓ.mirror.slope s| * √B ≤ w'
  split_field : ∀ s ∈ Icc 0 A.split.duration, (ℓ.split.w₁ + ℓ.split.w₂) / 2 * |ℓ.split.shape s| * √B ≤ w
  split_slope : ∀ s ∈ Icc 0 A.split.duration, (ℓ.split.w₁ + ℓ.split.w₂) / 2 * |ℓ.split.slope s| * √B ≤ w'
  doppler_nonneg : 0 ≤ V
  doppler : ∀ κ ∈ D₁, ∀ e, -2 ≤ m e → m e ≤ 2 → |A.c * (2 * ⟪κ + A.p + (m e : ℝ) • (A.p' - A.p), ℓ.photon⟫_ℝ + ‖ℓ.photon‖ ^ 2)| ≤ V
  shift_nonneg : 0 ≤ Y
  mirror_shift : ∀ κ ∈ D₁, ∀ a, |ℓ.mirror.lightShift 0 A.mirror.duration (A.mirrorBeam.strength (κ + A.site a)) - ℓ.mirror.lightShift 0 A.mirror.duration gM| ≤ Y
  split_shift : ∀ κ ∈ D₁, ∀ c : Fin 2 × Fin 2, |ℓ.split.lightShift 0 A.split.duration (A.splitBeam.strength (κ + (1 / 2 : ℝ) • (A.site c.1 + A.site c.2))) - ℓ.split.lightShift 0 A.split.duration gS| ≤ Y
```

### `PhyslibColdAtoms.Scattering.LightAtom.Careful`

The same for an atom whose Doppler shift in the pulse is at most the recoil frequency.

```lean
structure PhyslibColdAtoms.Scattering.LightAtom.Careful {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  (D₁ : Set PhyslibColdAtoms.Scattering.Space3) (B w w' V Y gM gS : ℝ) : Prop
```

Definition:

```lean
structure Careful (D₁ : Set Space3) (B w w' V Y gM gS : ℝ) : Prop extends ℓ.Beams D₁ B w w' V Y gM gS where
  recoil_pos : 0 < A.recoil
  window : ∀ κ ∈ D₁, |A.detuning κ| ≤ A.recoil
```

### `PhyslibColdAtoms.Scattering.LightAtom.off`

**How far the two pulses of an atom are off**, as a part of the amplitude: twice for the mirror pulse, and four times for the splitting pulse.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.off {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  (w w' V Y : ℝ) : ℝ
```

Definition:

```lean
noncomputable def off (w w' V Y : ℝ) : ℝ := 2 * (lightOff w w' ℓ.mirror.D (V + 5 * A.recoil) A.recoil A.mirror.duration + Y) + 4 * (lightOff w w' ℓ.mirror.D (V + 5 * A.recoil) A.recoil A.split.duration + Y)
```

### `PhyslibColdAtoms.Scattering.LightFields.lightShift_start`

The light shift doesn't depend on when the pulse starts.

```lean
theorem PhyslibColdAtoms.Scattering.LightFields.lightShift_start
  (F : PhyslibColdAtoms.Scattering.LightFields) (s₀ T g : ℝ) :
  F.lightShift s₀ (s₀ + T) g = F.lightShift 0 T g
```

### `PhyslibColdAtoms.Scattering.LightAtom.Beams.oneAtom`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Beams.oneAtom {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  [Fintype ρ] [Fintype ε] {B : ℝ} {F : PhyslibColdAtoms.Scattering.LightFields} {φ T s₀ : ℝ}
  {g : PhyslibColdAtoms.Scattering.Space3 → ℝ} (cg : Continuous g)
  (hg : ∀ (v : PhyslibColdAtoms.Scattering.Space3), g v ≤ B) :
  ∃ M,
    (PhyslibColdAtoms.Scattering.lightLasers F φ 0 (A.rungEnergy r) ℓ.up r m T s₀ fun v =>
          √(g v)).OneAtom
      M (max 1 B)
```

Hypotheses:

- `cg : Continuous g`
- `hg : ∀ (v : PhyslibColdAtoms.Scattering.Space3), g v ≤ B`

### `PhyslibColdAtoms.Scattering.LightAtom.Beams.lasers`

**The lasers of the atom**, with all its states: the two of an ideal pulse, the other rungs and the excited states.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.Beams.lasers {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  [Fintype ρ] [Fintype ε] {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V Y gM gS : ℝ}
  (c : ℓ.Beams D₁ B w w' V Y gM gS) :
  PhyslibColdAtoms.Scattering.AtomLasers A (ρ ⊕ ε) Unit (max 1 B)
```

Definition:

```lean
noncomputable def lasers : AtomLasers A (ρ ⊕ ε) Unit (max 1 B) where
  energy := allEnergies (A.rungEnergy r) ℓ.up
  continuous_energy i := by
    rcases i with a | q | e
    exacts [A.continuous_rungEnergy r _, A.continuous_rungEnergy r _, ℓ.continuous_up e]
  energy_two := A.rungEnergy_inl r
  mirror _ := lightLasers ℓ.mirror A.χ 0 (A.rungEnergy r) ℓ.up r m A.mirror.duration 0 fun v => √(A.mirrorProfile v)
  split _ φ := lightLasers ℓ.split (φ + A.freq * A.delay) 0 (A.rungEnergy r) ℓ.up r m A.split.duration (A.mirror.duration + A.delay) fun v => √(A.splitProfile v)
  mirror_energy _ := rfl
  split_energy _ _ := rfl
  one _ φ := by
    obtain ⟨M₁, h₁⟩ := Beams.oneAtom (ℓ := ℓ) (F := ℓ.mirror) (φ := A.χ) (T := A.mirror.duration) (s₀ := 0) A.continuous_mirrorProfile fun v => c.mirror_le _
    obtain ⟨M₂, h₂⟩ := Beams.oneAtom (ℓ := ℓ) (F := ℓ.split) (φ := φ + A.freq * A.delay) (T := A.split.duration) (s₀ := A.mirror.duration + A.delay) A.continuous_splitProfile fun v => c.split_le _
    exact ⟨max M₁ M₂, ⟨⟨h₁.regular.mono (le_max_left _ _) le_rfl, h₁.nonneg.trans (le_max_left _ _), h₁.hermitian, h₁.switched⟩, h₁.bound, h₁.diag⟩,
      ⟨⟨h₂.regular.mono (le_max_right _ _) le_rfl, h₂.nonneg.trans (le_max_right _ _), h₂.hermitian, h₂.switched⟩, h₂.bound, h₂.diag⟩⟩
  turn _ _ := ph (-ℓ.mirror.lightShift 0 A.mirror.duration gM) * ph (-ℓ.split.lightShift 0 A.split.duration gS)
  norm_turn _ _ := by rw [norm_mul, norm_ph, norm_ph, one_mul]
```

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.gap`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.gap {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V Y gM gS) {κ : PhyslibColdAtoms.Scattering.Space3} (hκ : κ ∈ D₁) (j : ρ)
  (b : Fin 2) (h : r j = ![0, 1] b + 1 ∨ ![0, 1] b = r j + 1) :
  A.recoil ≤ |A.rungEnergy r (Sum.inr j) κ - A.rungEnergy r (Sum.inl b) κ|
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V Y gM gS`
- `hκ : κ ∈ D₁`
- `h : r j = ![0, 1] b + 1 ∨ ![0, 1] b = r j + 1`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.drift`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.drift {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V Y gM gS) {κ : PhyslibColdAtoms.Scattering.Space3} (hκ : κ ∈ D₁) (e : ε)
  (i : Fin 2 ⊕ ρ) (n : ℤ) (hi : PhyslibColdAtoms.Scattering.rungs r i = n) (h1 : -1 ≤ n)
  (h2 : n ≤ 2) (h : n = m e ∨ n = m e + 1) :
  |ℓ.up e κ - A.rungEnergy r i κ + ℓ.mirror.D| ≤ V + 5 * A.recoil
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V Y gM gS`
- `hκ : κ ∈ D₁`
- `hi : PhyslibColdAtoms.Scattering.rungs r i = n`
- `h1 : -1 ≤ n`
- `h2 : n ≤ 2`
- `h : n = m e ∨ n = m e + 1`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.near_mirror`

**The mirror pulse is near ideal.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.near_mirror {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V Y gM gS) [Fintype ρ] [Fintype ε] [DecidableEq ρ] [DecidableEq ε]
  {σ : ℝ} (h : A.mirror.duration ≤ σ) (a : Fin 2) :
  PhyslibColdAtoms.Scattering.NearIdeal
    (PhyslibColdAtoms.Scattering.lightLasers ℓ.mirror A.χ 0 (A.rungEnergy r) ℓ.up r m
      A.mirror.duration 0 fun v => √(A.mirrorProfile v))
    (A.mirrorTurn a) (A.velocity a) 0 σ D₁ a
    (PhyslibQuantumMechanics.Bragg.ph (-ℓ.mirror.lightShift 0 A.mirror.duration gM))
    (PhyslibColdAtoms.Scattering.lightOff w w' ℓ.mirror.D (V + 5 * A.recoil) A.recoil
        A.mirror.duration +
      Y)
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V Y gM gS`
- `h : A.mirror.duration ≤ σ`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.near_split`

**The splitting pulse is near ideal.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.near_split {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V Y gM gS) [Fintype ρ] [Fintype ε] [DecidableEq ρ] [DecidableEq ε]
  {ρ₀ ρ' : ℝ} (h0 : ρ₀ ≤ A.mirror.duration + A.delay)
  (h1 : A.mirror.duration + A.delay + A.split.duration ≤ ρ') (φ : ℝ) (d : Fin 2 × Fin 2) :
  PhyslibColdAtoms.Scattering.NearIdeal
    (PhyslibColdAtoms.Scattering.lightLasers ℓ.split (φ + A.freq * A.delay) 0 (A.rungEnergy r) ℓ.up
      r m A.split.duration (A.mirror.duration + A.delay) fun v => √(A.splitProfile v))
    (A.splitTurn φ d) (fun κ => (1 / 2) • (A.velocity d.1 κ + A.velocity d.2 κ)) ρ₀ ρ' D₁ d.2
    (PhyslibQuantumMechanics.Bragg.ph (-ℓ.split.lightShift 0 A.split.duration gS))
    (PhyslibColdAtoms.Scattering.lightOff w w' ℓ.mirror.D (V + 5 * A.recoil) A.recoil
        A.split.duration +
      Y)
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V Y gM gS`
- `h0 : ρ₀ ≤ A.mirror.duration + A.delay`
- `h1 : A.mirror.duration + A.delay + A.split.duration ≤ ρ'`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.bound_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.bound_nonneg {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V Y gM gS) : 0 ≤ B
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V Y gM gS`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.w_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.w_nonneg {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V Y gM gS) : 0 ≤ w
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V Y gM gS`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.w'_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.w'_nonneg {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V Y gM gS) : 0 ≤ w'
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V Y gM gS`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.lightOff_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.lightOff_nonneg {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V Y gM gS) {T : ℝ} (T0 : 0 ≤ T) :
  0 ≤ PhyslibColdAtoms.Scattering.lightOff w w' ℓ.mirror.D (V + 5 * A.recoil) A.recoil T
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V Y gM gS`
- `T0 : 0 ≤ T`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.off_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.off_nonneg {ρ ε : Type} {r : ρ → ℤ} {m : ε → ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V Y gM gS) : 0 ≤ ℓ.off w w' V Y
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V Y gM gS`

## C. The pair

### `PhyslibColdAtoms.Scattering.LightAtom.near`

**The lasers of a pair of atoms with excited states are near ideal**: after both pulses the amplitudes are off by at most the sum of `LightAtom.off` for the two atoms.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.near {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ρ₂ ε₁ ε₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype ε₁] [Fintype ε₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] [DecidableEq ε₁] [DecidableEq ε₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ} {m₁ : ε₁ → ℤ}
  {m₂ : ε₂ → ℤ} {ℓ₁ : PhyslibColdAtoms.Scattering.LightAtom A₁ r₁ m₁}
  {ℓ₂ : PhyslibColdAtoms.Scattering.LightAtom A₂ r₂ m₂}
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  {B w₁ w₁' V₁ Y₁ gM₁ gS₁ w₂ w₂' V₂ Y₂ gM₂ gS₂ σ ρ₀ ρ' : ℝ}
  (c₁ : ℓ₁.Careful D₁ B w₁ w₁' V₁ Y₁ gM₁ gS₁) (c₂ : ℓ₂.Careful D₂ B w₂ w₂' V₂ Y₂ gM₂ gS₂)
  (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ')
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (hD : ∀ κ ∈ D, WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) :
  ⋯.lasers.Near ⋯.lasers D σ ρ₀ ρ' (ℓ₁.off w₁ w₁' V₁ Y₁ + ℓ₂.off w₂ w₂' V₂ Y₂)
```

Hypotheses:

- `c₁ : ℓ₁.Careful D₁ B w₁ w₁' V₁ Y₁ gM₁ gS₁`
- `c₂ : ℓ₂.Careful D₂ B w₂ w₂' V₂ Y₂ gM₂ gS₂`
- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `hD : ∀ κ ∈ D, WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂`
