# A flying atom with an excited state, in beams of light

Module `PhyslibColdAtoms.Scattering.LightAtom`, source [`PhyslibColdAtoms/Scattering/LightAtom.lean`](../../../PhyslibColdAtoms/Scattering/LightAtom.lean).

## Overview

An atom flies through a mirror pulse and a splitting pulse. Each pulse is made of two beams of light that couple the atom to an excited state, in each momentum state. Long after the collision each part of the atom is at a known place in
the beams, where a pulse of light is almost an ideal pulse. So the lasers of the atom are near ideal. The excited states may go on to any
other states, for instance by the emission of a photon (`LightField`).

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

### `PhyslibColdAtoms.Scattering.PassOn.phase`

The free phases of the states don't change how fast the excited states go on to others.

```lean
theorem PhyslibColdAtoms.Scattering.PassOn.phase {ε : Type} [Fintype ε] {m : ε → Option ℤ} {K : ε → ε → ℂ}
  {β : ℝ} (h : PhyslibColdAtoms.Scattering.PassOn m K β) (s : ℝ) (x : ε → ℝ) :
  PhyslibColdAtoms.Scattering.PassOn m
    (fun e e' => K e e' * PhyslibQuantumMechanics.Bragg.ph (s * (x e - x e'))) β
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.PassOn m K β`

### `PhyslibColdAtoms.Scattering.light_nearIdeal`

**A pulse of light acts on an atom at a known place almost as an ideal pulse.** `g` is the profile of the pulse, so the fields have the profile `√g`. For momenta in `D₁` the light shift differs from that at the strength `g₀` by at most `Y`. `Q` is
what the excited states do apart from the light, at all times.

```lean
theorem PhyslibColdAtoms.Scattering.light_nearIdeal {ρ ε : Type} [Fintype ρ] [Fintype ε] [DecidableEq ρ]
  [DecidableEq ε] {r : ρ → ℤ} {m : ε → Option ℤ} {F : PhyslibColdAtoms.Scattering.LightFields}
  {E : Fin 2 ⊕ ρ → PhyslibColdAtoms.Scattering.Space3 → ℝ}
  {P : PhyslibQuantumMechanics.Bragg.PulseShape} {g : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (R : PhyslibColdAtoms.Scattering.Rungs r m) (cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (E i))
  {Q : PhyslibColdAtoms.Scattering.Lasers ε PhyslibColdAtoms.Scattering.Space3} {A₀ H₀ β : ℝ}
  (hQ : Q.OneAtom A₀ H₀) (β0 : 0 ≤ β)
  (pass :
    ∀ (s : ℝ) (v : PhyslibColdAtoms.Scattering.Space3),
      PhyslibColdAtoms.Scattering.PassOn m (fun e e' => Q.strength e e' s * Q.profile e e' v) β)
  (cg : Continuous g) (g0 : ∀ (v : PhyslibColdAtoms.Scattering.Space3), 0 ≤ g v) {B : ℝ}
  (hB : ∀ (v : PhyslibColdAtoms.Scattering.Space3), g v ≤ B)
  (hP : ∀ (s : ℝ), P.strength s = F.w₁ * F.w₂ * F.shape s ^ 2 / (2 * |F.D|))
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
      ∀ (e : ε) (k : ℤ) (i : Fin 2 ⊕ ρ) (n : ℤ),
        m e = some k →
          PhyslibColdAtoms.Scattering.rungs r i = n →
            -1 ≤ n → n ≤ 2 → n = k ∨ n = k + 1 → |Q.energy e κ - E i κ + F.D| ≤ ν)
  (shift :
    ∀ κ ∈ D₁,
      |F.lightShift s₀ (s₀ + P.duration) (g (u κ)) - F.lightShift s₀ (s₀ + P.duration) g₀| ≤ Y)
  (b : Fin 2) :
  PhyslibColdAtoms.Scattering.NearIdeal
    (PhyslibColdAtoms.Scattering.lightLasers F φ 0 E Q r m P.duration s₀ fun v => √(g v))
    (PhyslibColdAtoms.Scattering.beamMatrix (fun a => E (Sum.inl a)) P s₀ g0 φ u) u σ₀ σ₁ D₁ b
    (PhyslibQuantumMechanics.Bragg.ph (-F.lightShift s₀ (s₀ + P.duration) g₀))
    (PhyslibColdAtoms.Scattering.lightOff w w' |F.D| (ν + β) G P.duration + Y)
```

Hypotheses:

- `R : PhyslibColdAtoms.Scattering.Rungs r m`
- `cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (E i)`
- `hQ : Q.OneAtom A₀ H₀`
- `β0 : 0 ≤ β`
- `pass : ∀ (s : ℝ) (v : PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.PassOn m (fun e e' => Q.strength e e' s * Q.profile e e' v) β`
- `cg : Continuous g`
- `g0 : ∀ (v : PhyslibColdAtoms.Scattering.Space3), 0 ≤ g v`
- `hB : ∀ (v : PhyslibColdAtoms.Scattering.Space3), g v ≤ B`
- `hP : ∀ (s : ℝ), P.strength s = F.w₁ * F.w₂ * F.shape s ^ 2 / (2 * |F.D|)`
- `cu : Continuous u`
- `h0 : σ₀ ≤ s₀`
- `h1 : s₀ + P.duration ≤ σ₁`
- `field : ∀ s ∈ Set.Icc 0 P.duration, (F.w₁ + F.w₂) / 2 * |F.shape s| * √B ≤ w`
- `slope : ∀ s ∈ Set.Icc 0 P.duration, (F.w₁ + F.w₂) / 2 * |F.slope s| * √B ≤ w'`
- `hG : 0 < G`
- `gap : ∀ κ ∈ D₁, ∀ (j : ρ) (b : Fin 2), r j = ![0, 1] b + 1 ∨ ![0, 1] b = r j + 1 → G ≤ |E (Sum.inr j) κ - E (Sum.inl b) κ|`
- `ν0 : 0 ≤ ν`
- `drift : ∀ κ ∈ D₁, ∀ (e : ε) (k : ℤ) (i : Fin 2 ⊕ ρ) (n : ℤ), m e = some k → PhyslibColdAtoms.Scattering.rungs r i = n → -1 ≤ n → n ≤ 2 → n = k ∨ n = k + 1 → |Q.energy e κ - E i κ + F.D| ≤ ν`
- `shift : ∀ κ ∈ D₁, |F.lightShift s₀ (s₀ + P.duration) (g (u κ)) - F.lightShift s₀ (s₀ + P.duration) g₀| ≤ Y`

### `PhyslibColdAtoms.Scattering.AtomLasers.Ideal`

**Both pulses of the lasers of one atom are near ideal**, for momenta in `D₁`: the mirror pulse up to `z`, and the splitting pulse up to `w`.

```lean
def PhyslibColdAtoms.Scattering.AtomLasers.Ideal {ρ : Type} [Fintype ρ] [DecidableEq ρ]
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {B : ℝ}
  (k : PhyslibColdAtoms.Scattering.AtomLasers A ρ Unit B)
  (D₁ : Set PhyslibColdAtoms.Scattering.Space3) (σ ρ₀ ρ' z w : ℝ) : Prop
```

Definition:

```lean
def AtomLasers.Ideal {ρ : Type} [Fintype ρ] [DecidableEq ρ] {A : FlyingAtom} {B : ℝ} (k : AtomLasers A ρ Unit B) (D₁ : Set Space3) (σ ρ₀ ρ' z w : ℝ) : Prop :=
  ∃ γ η : ℂ, ‖γ‖ = 1 ∧ ‖η‖ = 1 ∧ (∀ φ, k.turn () φ = γ * η) ∧ (∀ a, NearIdeal (k.mirror ()) (A.mirrorTurn a) (A.velocity a) 0 σ D₁ a γ z) ∧
    ∀ φ (d : Fin 2 × Fin 2), NearIdeal (k.split () φ) (A.splitTurn φ d) (fun κ => (1 / 2 : ℝ) • (A.velocity d.1 κ + A.velocity d.2 κ)) ρ₀ ρ' D₁ d.2 η w
```

### `PhyslibColdAtoms.Scattering.AtomLasers.Ideal.near`

**Then the lasers of a pair are near ideal**: after both pulses the amplitudes are off by at most twice what the mirror pulses and four times what the splitting pulses are off by.

```lean
theorem PhyslibColdAtoms.Scattering.AtomLasers.Ideal.near {ρ₁ ρ₂ : Type} [Fintype ρ₁] [Fintype ρ₂]
  [DecidableEq ρ₁] [DecidableEq ρ₂] {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {B σ ρ₀ ρ' z₁ w₁ z₂ w₂ : ℝ} {k₁ : PhyslibColdAtoms.Scattering.AtomLasers A₁ ρ₁ Unit B}
  {k₂ : PhyslibColdAtoms.Scattering.AtomLasers A₂ ρ₂ Unit B}
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3} (h₁ : k₁.Ideal D₁ σ ρ₀ ρ' z₁ w₁)
  (h₂ : k₂.Ideal D₂ σ ρ₀ ρ' z₂ w₂) (z0 : 0 ≤ z₁ + z₂) (w0 : 0 ≤ w₁ + w₂)
  (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ')
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (hD : ∀ κ ∈ D, WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) :
  k₁.Near k₂ D σ ρ₀ ρ' (2 * (z₁ + z₂) + 4 * (w₁ + w₂))
```

Hypotheses:

- `h₁ : k₁.Ideal D₁ σ ρ₀ ρ' z₁ w₁`
- `h₂ : k₂.Ideal D₂ σ ρ₀ ρ' z₂ w₂`
- `z0 : 0 ≤ z₁ + z₂`
- `w0 : 0 ≤ w₁ + w₂`
- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `hD : ∀ κ ∈ D, WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂`

## B. The atom

### `PhyslibColdAtoms.Scattering.LightAtom`

**A flying atom with an excited state.** The mirror pulse and the splitting pulse are made of two beams each, with the same detuning `D`, above the resonance or below it for `D < 0`. The first beam gives the atom the momentum `photon` on the way to the excited state, and the
second one takes it back so that the momentum of the ladder is left. The states in `ε` with a rung are the excited states that the beams reach. The others are everything that the excited states go on to, for instance the atom with a
photon that it has emitted. `around` and `around'` hold the energies of the states in `ε` over `ħ`, in the frame that turns with the light, and all that couples these states to each other during the two pulses.

```lean
structure PhyslibColdAtoms.Scattering.LightAtom {ρ ε : Type} (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (r : ρ → ℤ) (m : ε → Option ℤ) : Type
```

Definition:

```lean
structure LightAtom (A : FlyingAtom) (r : ρ → ℤ) (m : ε → Option ℤ) where
  photon : Space3
  mirror : LightFields
  split : LightFields
  same : split.D = mirror.D
  rungs : Rungs r m
  mirror_eq : ∀ s, A.mirror.strength s = mirror.w₁ * mirror.w₂ * mirror.shape s ^ 2 / (2 * |mirror.D|)
  split_eq : ∀ s, A.split.strength s = split.w₁ * split.w₂ * split.shape s ^ 2 / (2 * |split.D|)
  around : Lasers ε Space3
  around' : ℝ → Lasers ε Space3
  energy_eq : ∀ φ, (around' φ).energy = around.energy
  free : ∀ e, FlyingAtom.Kinetic₁ A.c (around.energy e)
  excited : ∀ e k, m e = some k → ∀ κ, around.energy e κ = A.c * ‖κ + A.p + (k : ℝ) • (A.p' - A.p) + photon‖ ^ 2 - k * A.freq - mirror.D
```

### `PhyslibColdAtoms.Scattering.LightAtom.kinetic₁_energies`

In all its states the atom has the kinetic energy of the same mass.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.kinetic₁_energies {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  (i : Fin 2 ⊕ ρ ⊕ ε) :
  PhyslibColdAtoms.Scattering.FlyingAtom.Kinetic₁ A.c
    (PhyslibColdAtoms.Scattering.allEnergies (A.rungEnergy r) ℓ.around.energy i)
```

### `PhyslibColdAtoms.Scattering.LightAtom.excited_eq`

**The energies of the excited states**: the kinetic energy with the momentum of the photon, less the detuning. This is the change with the motion of the atom and its recoil.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.excited_eq {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  {e : ε} {k : ℤ} (he : m e = some k) (κ : PhyslibColdAtoms.Scattering.Space3) :
  ℓ.around.energy e κ =
    A.energy 0 κ - ↑k * A.detuning κ + ↑k * (↑k - 1) * A.recoil +
        A.c * (2 * inner ℝ (κ + A.p + ↑k • (A.p' - A.p)) ℓ.photon + ‖ℓ.photon‖ ^ 2) -
      ℓ.mirror.D
```

Hypotheses:

- `he : m e = some k`

### `PhyslibColdAtoms.Scattering.LightAtom.Beams`

**What the bounds need of the beams**, for momenta in `D₁`: relative strengths of at most `B`, couplings of at most `w` with slopes of at most `w'`, a Doppler shift and recoil of the light of at most `V`, excited states that go on to others at most at the rate `β`, and light shifts that are the
same at all places up to `Y`. `gM` and `gS` are the strengths of the pulses for the common light shift.

```lean
structure PhyslibColdAtoms.Scattering.LightAtom.Beams {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  [Fintype ε] (D₁ : Set PhyslibColdAtoms.Scattering.Space3) (B w w' V β Y gM gS : ℝ) : Prop
```

Definition:

```lean
structure Beams [Fintype ε] (D₁ : Set Space3) (B w w' V β Y gM gS : ℝ) : Prop where
  mirror_le : ∀ κ, A.mirrorBeam.strength κ ≤ B
  split_le : ∀ κ, A.splitBeam.strength κ ≤ B
  mirror_field : ∀ s ∈ Icc 0 A.mirror.duration, (ℓ.mirror.w₁ + ℓ.mirror.w₂) / 2 * |ℓ.mirror.shape s| * √B ≤ w
  mirror_slope : ∀ s ∈ Icc 0 A.mirror.duration, (ℓ.mirror.w₁ + ℓ.mirror.w₂) / 2 * |ℓ.mirror.slope s| * √B ≤ w'
  split_field : ∀ s ∈ Icc 0 A.split.duration, (ℓ.split.w₁ + ℓ.split.w₂) / 2 * |ℓ.split.shape s| * √B ≤ w
  split_slope : ∀ s ∈ Icc 0 A.split.duration, (ℓ.split.w₁ + ℓ.split.w₂) / 2 * |ℓ.split.slope s| * √B ≤ w'
  doppler_nonneg : 0 ≤ V
  doppler : ∀ κ ∈ D₁, ∀ k : ℤ, -2 ≤ k → k ≤ 2 → |A.c * (2 * ⟪κ + A.p + (k : ℝ) • (A.p' - A.p), ℓ.photon⟫_ℝ + ‖ℓ.photon‖ ^ 2)| ≤ V
  β_nonneg : 0 ≤ β
  tame : ∀ φ, ∃ M, ℓ.around.OneAtom M (max 1 B) ∧ (ℓ.around' φ).OneAtom M (max 1 B)
  passOn : ∀ s v, PassOn m (fun e e' => ℓ.around.strength e e' s * ℓ.around.profile e e' v) β
  passOn' : ∀ φ s v, PassOn m (fun e e' => (ℓ.around' φ).strength e e' s * (ℓ.around' φ).profile e e' v) β
  shift_nonneg : 0 ≤ Y
  mirror_shift : ∀ κ ∈ D₁, ∀ a, |ℓ.mirror.lightShift 0 A.mirror.duration (A.mirrorBeam.strength (κ + A.site a)) - ℓ.mirror.lightShift 0 A.mirror.duration gM| ≤ Y
  split_shift : ∀ κ ∈ D₁, ∀ c : Fin 2 × Fin 2, |ℓ.split.lightShift 0 A.split.duration (A.splitBeam.strength (κ + (1 / 2 : ℝ) • (A.site c.1 + A.site c.2))) - ℓ.split.lightShift 0 A.split.duration gS| ≤ Y
```

### `PhyslibColdAtoms.Scattering.LightAtom.Careful`

The same for an atom whose Doppler shift in the pulse is at most the recoil frequency.

```lean
structure PhyslibColdAtoms.Scattering.LightAtom.Careful {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  [Fintype ε] (D₁ : Set PhyslibColdAtoms.Scattering.Space3) (B w w' V β Y gM gS : ℝ) : Prop
```

Definition:

```lean
structure Careful [Fintype ε] (D₁ : Set Space3) (B w w' V β Y gM gS : ℝ) : Prop extends ℓ.Beams D₁ B w w' V β Y gM gS where
  recoil_pos : 0 < A.recoil
  window : ∀ κ ∈ D₁, |A.detuning κ| ≤ A.recoil
```

### `PhyslibColdAtoms.Scattering.LightAtom.off`

**How far the two pulses of an atom are off**, as a part of the amplitude: twice for the mirror pulse, and four times for the splitting pulse.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.off {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} (ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m)
  (w w' V β Y : ℝ) : ℝ
```

Definition:

```lean
noncomputable def off (w w' V β Y : ℝ) : ℝ := 2 * (lightOff w w' |ℓ.mirror.D| (V + 5 * A.recoil + β) A.recoil A.mirror.duration + Y) + 4 * (lightOff w w' |ℓ.mirror.D| (V + 5 * A.recoil + β) A.recoil A.split.duration + Y)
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
theorem PhyslibColdAtoms.Scattering.LightAtom.Beams.oneAtom {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} [Fintype ρ] [Fintype ε] {B : ℝ}
  {F : PhyslibColdAtoms.Scattering.LightFields}
  {Q : PhyslibColdAtoms.Scattering.Lasers ε PhyslibColdAtoms.Scattering.Space3} {A₀ : ℝ}
  (hQ : Q.OneAtom A₀ (max 1 B)) (R : PhyslibColdAtoms.Scattering.Rungs r m) {φ T s₀ : ℝ}
  {g : PhyslibColdAtoms.Scattering.Space3 → ℝ} (cg : Continuous g)
  (hg : ∀ (v : PhyslibColdAtoms.Scattering.Space3), g v ≤ B) :
  ∃ M,
    (PhyslibColdAtoms.Scattering.lightLasers F φ 0 (A.rungEnergy r) Q r m T s₀ fun v =>
          √(g v)).OneAtom
      M (max 1 B)
```

Hypotheses:

- `hQ : Q.OneAtom A₀ (max 1 B)`
- `R : PhyslibColdAtoms.Scattering.Rungs r m`
- `cg : Continuous g`
- `hg : ∀ (v : PhyslibColdAtoms.Scattering.Space3), g v ≤ B`

### `PhyslibColdAtoms.Scattering.LightAtom.Beams.lasers`

**The lasers of the atom**, with all its states: the two of an ideal pulse, the other rungs, the excited states and what they go on to.

```lean
def PhyslibColdAtoms.Scattering.LightAtom.Beams.lasers {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  [Fintype ρ] [Fintype ε] {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : ℓ.Beams D₁ B w w' V β Y gM gS) :
  PhyslibColdAtoms.Scattering.AtomLasers A (ρ ⊕ ε) Unit (max 1 B)
```

Definition:

```lean
noncomputable def lasers : AtomLasers A (ρ ⊕ ε) Unit (max 1 B) where
  energy := allEnergies (A.rungEnergy r) ℓ.around.energy
  continuous_energy i := by
    rcases i with a | q | e
    exacts [A.continuous_rungEnergy r _, A.continuous_rungEnergy r _, by obtain ⟨_, h, -⟩ := c.tame 0; exact h.regular.energy e]
  energy_two := A.rungEnergy_inl r
  mirror _ := lightLasers ℓ.mirror A.χ 0 (A.rungEnergy r) ℓ.around r m A.mirror.duration 0 fun v => √(A.mirrorProfile v)
  split _ φ := lightLasers ℓ.split (φ + A.freq * A.delay) 0 (A.rungEnergy r) (ℓ.around' φ) r m A.split.duration (A.mirror.duration + A.delay) fun v => √(A.splitProfile v)
  mirror_energy _ := rfl
  split_energy _ φ := by change allEnergies _ (ℓ.around' φ).energy = _; rw [ℓ.energy_eq]
  one _ φ := by
    obtain ⟨M₀, q₁, q₂⟩ := c.tame φ
    obtain ⟨M₁, h₁⟩ := oneAtom (F := ℓ.mirror) q₁ ℓ.rungs (φ := A.χ) (T := A.mirror.duration) (s₀ := 0) A.continuous_mirrorProfile fun v => c.mirror_le _
    obtain ⟨M₂, h₂⟩ := oneAtom (F := ℓ.split) q₂ ℓ.rungs (φ := φ + A.freq * A.delay) (T := A.split.duration) (s₀ := A.mirror.duration + A.delay) A.continuous_splitProfile fun v => c.split_le _
    exact ⟨max M₁ M₂, ⟨⟨h₁.regular.mono (le_max_left _ _) le_rfl, h₁.nonneg.trans (le_max_left _ _), h₁.hermitian, h₁.switched⟩, h₁.bound, h₁.diag⟩,
      ⟨⟨h₂.regular.mono (le_max_right _ _) le_rfl, h₂.nonneg.trans (le_max_right _ _), h₂.hermitian, h₂.switched⟩, h₂.bound, h₂.diag⟩⟩
  turn _ _ := ph (-ℓ.mirror.lightShift 0 A.mirror.duration gM) * ph (-ℓ.split.lightShift 0 A.split.duration gS)
  norm_turn _ _ := by rw [norm_mul, norm_ph, norm_ph, one_mul]
```

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.gap`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.gap {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  [Fintype ε] {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V β Y gM gS) {κ : PhyslibColdAtoms.Scattering.Space3} (hκ : κ ∈ D₁)
  (j : ρ) (b : Fin 2) (h : r j = ![0, 1] b + 1 ∨ ![0, 1] b = r j + 1) :
  A.recoil ≤ |A.rungEnergy r (Sum.inr j) κ - A.rungEnergy r (Sum.inl b) κ|
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V β Y gM gS`
- `hκ : κ ∈ D₁`
- `h : r j = ![0, 1] b + 1 ∨ ![0, 1] b = r j + 1`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.drift`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.drift {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  [Fintype ε] {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V β Y gM gS) {κ : PhyslibColdAtoms.Scattering.Space3} (hκ : κ ∈ D₁)
  (e : ε) (k : ℤ) (i : Fin 2 ⊕ ρ) (n : ℤ) (he : m e = some k)
  (hi : PhyslibColdAtoms.Scattering.rungs r i = n) (h1 : -1 ≤ n) (h2 : n ≤ 2)
  (h : n = k ∨ n = k + 1) :
  |ℓ.around.energy e κ - A.rungEnergy r i κ + ℓ.mirror.D| ≤ V + 5 * A.recoil
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V β Y gM gS`
- `hκ : κ ∈ D₁`
- `he : m e = some k`
- `hi : PhyslibColdAtoms.Scattering.rungs r i = n`
- `h1 : -1 ≤ n`
- `h2 : n ≤ 2`
- `h : n = k ∨ n = k + 1`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.near_mirror`

**The mirror pulse is near ideal.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.near_mirror {ρ ε : Type} {r : ρ → ℤ}
  {m : ε → Option ℤ} {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m} [Fintype ε]
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V β Y gM gS) [Fintype ρ] [DecidableEq ρ] [DecidableEq ε] {σ : ℝ}
  (h : A.mirror.duration ≤ σ) (a : Fin 2) :
  PhyslibColdAtoms.Scattering.NearIdeal
    (PhyslibColdAtoms.Scattering.lightLasers ℓ.mirror A.χ 0 (A.rungEnergy r) ℓ.around r m
      A.mirror.duration 0 fun v => √(A.mirrorProfile v))
    (A.mirrorTurn a) (A.velocity a) 0 σ D₁ a
    (PhyslibQuantumMechanics.Bragg.ph (-ℓ.mirror.lightShift 0 A.mirror.duration gM))
    (PhyslibColdAtoms.Scattering.lightOff w w' |ℓ.mirror.D| (V + 5 * A.recoil + β) A.recoil
        A.mirror.duration +
      Y)
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V β Y gM gS`
- `h : A.mirror.duration ≤ σ`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.near_split`

**The splitting pulse is near ideal.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.near_split {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  [Fintype ε] {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V β Y gM gS) [Fintype ρ] [DecidableEq ρ] [DecidableEq ε] {ρ₀ ρ' : ℝ}
  (h0 : ρ₀ ≤ A.mirror.duration + A.delay) (h1 : A.mirror.duration + A.delay + A.split.duration ≤ ρ')
  (φ : ℝ) (d : Fin 2 × Fin 2) :
  PhyslibColdAtoms.Scattering.NearIdeal
    (PhyslibColdAtoms.Scattering.lightLasers ℓ.split (φ + A.freq * A.delay) 0 (A.rungEnergy r)
      (ℓ.around' φ) r m A.split.duration (A.mirror.duration + A.delay) fun v => √(A.splitProfile v))
    (A.splitTurn φ d) (fun κ => (1 / 2) • (A.velocity d.1 κ + A.velocity d.2 κ)) ρ₀ ρ' D₁ d.2
    (PhyslibQuantumMechanics.Bragg.ph (-ℓ.split.lightShift 0 A.split.duration gS))
    (PhyslibColdAtoms.Scattering.lightOff w w' |ℓ.mirror.D| (V + 5 * A.recoil + β) A.recoil
        A.split.duration +
      Y)
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V β Y gM gS`
- `h0 : ρ₀ ≤ A.mirror.duration + A.delay`
- `h1 : A.mirror.duration + A.delay + A.split.duration ≤ ρ'`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.ideal`

**Both pulses of light are near ideal.**

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.ideal {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  [Fintype ε] {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V β Y gM gS) [Fintype ρ] [DecidableEq ρ] [DecidableEq ε] {σ ρ₀ ρ' : ℝ}
  (h : A.mirror.duration ≤ σ) (h0 : ρ₀ ≤ A.mirror.duration + A.delay)
  (h1 : A.mirror.duration + A.delay + A.split.duration ≤ ρ') :
  ⋯.lasers.Ideal D₁ σ ρ₀ ρ'
    (PhyslibColdAtoms.Scattering.lightOff w w' |ℓ.mirror.D| (V + 5 * A.recoil + β) A.recoil
        A.mirror.duration +
      Y)
    (PhyslibColdAtoms.Scattering.lightOff w w' |ℓ.mirror.D| (V + 5 * A.recoil + β) A.recoil
        A.split.duration +
      Y)
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V β Y gM gS`
- `h : A.mirror.duration ≤ σ`
- `h0 : ρ₀ ≤ A.mirror.duration + A.delay`
- `h1 : A.mirror.duration + A.delay + A.split.duration ≤ ρ'`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.bound_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.bound_nonneg {ρ ε : Type} {r : ρ → ℤ}
  {m : ε → Option ℤ} {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m} [Fintype ε]
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V β Y gM gS) : 0 ≤ B
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V β Y gM gS`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.w_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.w_nonneg {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  [Fintype ε] {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V β Y gM gS) : 0 ≤ w
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V β Y gM gS`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.w'_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.w'_nonneg {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  [Fintype ε] {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V β Y gM gS) : 0 ≤ w'
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V β Y gM gS`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.lightOff_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.lightOff_nonneg {ρ ε : Type} {r : ρ → ℤ}
  {m : ε → Option ℤ} {A : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m} [Fintype ε]
  {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V β Y gM gS) {T : ℝ} (T0 : 0 ≤ T) :
  0 ≤ PhyslibColdAtoms.Scattering.lightOff w w' |ℓ.mirror.D| (V + 5 * A.recoil + β) A.recoil T
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V β Y gM gS`
- `T0 : 0 ≤ T`

### `PhyslibColdAtoms.Scattering.LightAtom.Careful.off_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.Careful.off_nonneg {ρ ε : Type} {r : ρ → ℤ} {m : ε → Option ℤ}
  {A : PhyslibColdAtoms.Scattering.FlyingAtom} {ℓ : PhyslibColdAtoms.Scattering.LightAtom A r m}
  [Fintype ε] {D₁ : Set PhyslibColdAtoms.Scattering.Space3} {B w w' V β Y gM gS : ℝ}
  (c : ℓ.Careful D₁ B w w' V β Y gM gS) : 0 ≤ ℓ.off w w' V β Y
```

Hypotheses:

- `c : ℓ.Careful D₁ B w w' V β Y gM gS`

## C. The pair

### `PhyslibColdAtoms.Scattering.LightAtom.near`

**The lasers of a pair of atoms with excited states are near ideal**: after both pulses the amplitudes are off by at most the sum of `LightAtom.off` for the two atoms.

```lean
theorem PhyslibColdAtoms.Scattering.LightAtom.near {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {ρ₁ ρ₂ ε₁ ε₂ : Type} [Fintype ρ₁] [Fintype ρ₂] [Fintype ε₁] [Fintype ε₂] [DecidableEq ρ₁]
  [DecidableEq ρ₂] [DecidableEq ε₁] [DecidableEq ε₂] {r₁ : ρ₁ → ℤ} {r₂ : ρ₂ → ℤ}
  {m₁ : ε₁ → Option ℤ} {m₂ : ε₂ → Option ℤ} {ℓ₁ : PhyslibColdAtoms.Scattering.LightAtom A₁ r₁ m₁}
  {ℓ₂ : PhyslibColdAtoms.Scattering.LightAtom A₂ r₂ m₂}
  {D₁ D₂ : Set PhyslibColdAtoms.Scattering.Space3}
  {B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁ w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂ σ ρ₀ ρ' : ℝ}
  (c₁ : ℓ₁.Careful D₁ B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁) (c₂ : ℓ₂.Careful D₂ B w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂)
  (I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ')
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (hD : ∀ κ ∈ D, WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂) :
  ⋯.lasers.Near ⋯.lasers D σ ρ₀ ρ' (ℓ₁.off w₁ w₁' V₁ β₁ Y₁ + ℓ₂.off w₂ w₂' V₂ β₂ Y₂)
```

Hypotheses:

- `c₁ : ℓ₁.Careful D₁ B w₁ w₁' V₁ β₁ Y₁ gM₁ gS₁`
- `c₂ : ℓ₂.Careful D₂ B w₂ w₂' V₂ β₂ Y₂ gM₂ gS₂`
- `I : PhyslibColdAtoms.Scattering.InTime A₁ A₂ B σ ρ₀ ρ'`
- `hD : ∀ κ ∈ D, WithLp.fst κ ∈ D₁ ∧ WithLp.snd κ ∈ D₂`
