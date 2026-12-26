# The three places of an atom, from its equation of motion

Module `PhyslibColdAtoms.Scattering.AtomPlaces`, source [`PhyslibColdAtoms/Scattering/AtomPlaces.lean`](../../../PhyslibColdAtoms/Scattering/AtomPlaces.lean).

## Overview

An atom with two momentum states sees a mirror pulse at the time `t` after the collision, and a splitting pulse about as long after it. Four paths lead to three places. This
file proves that the counts of a pair after both pulses settle to those of the model in `PathPulses` and `LaserBeams`, which adds the three places as counts.

## Key results

* `FlyingAtom` : an atom with its two states, its two beams and the delay of its splitting pulse.
* `FlyingAtom.way_place` : the paths to one place add up to the matrix of the model.
* `PairFlight` : **the equation of motion of a pair** from the start of the mirror pulses to the end of the splitting pulses.
* `sum_countIn_places` : the parts of a pair, counted place by place, are what the model says.
* `tendsto_pair_counts` : **the counts settle to those of the model.** Each path sees the beam at its own place, and what the mirror pulses miss doesn't interfere.

## Hypotheses

Two momentum states per atom, with kinetic energies `c‖κ + p‖²`. `LadderBell` drops this for pulses that are gentle against the recoil frequency. The lasers are resonant for one momentum `κ₀`, and their frequency is constant during a pulse. The splitting pulse comes at
the time `2t`, plus the length of the mirror pulse and a fixed delay. A width of a beam in momentum is a width in space over the time of flight. The laser phase of the splitting pulse is
counted in the frame of the lasers from the end of the mirror pulse, so a delay adds its own phase (`splitLaser`).

## A. One atom and its two pulses

### `PhyslibColdAtoms.Scattering.FlyingAtom`

**An atom with its mirror pulse and its splitting pulse.** `c` is `ħ/2m`. The lasers move the atom between the momenta `κ + p` and `κ + p'`, and are on resonance for `κ₀`.
The splitting pulse comes later after the mirror pulse, by `delay`, than the mirror pulse after the collision.

```lean
structure PhyslibColdAtoms.Scattering.FlyingAtom : Type
```

Definition:

```lean
structure FlyingAtom where
  c : ℝ
  c_pos : 0 < c
  p : Space3
  p' : Space3
  κ₀ : Space3
  mirror : PulseShape
  split : PulseShape
  mirrorBeam : BeamProfile
  splitBeam : BeamProfile
  χ : ℝ
  delay : ℝ
```

### `PhyslibColdAtoms.Scattering.meet`

The place of the part of an atom that is in the state `c.1` before the mirror pulse and in the state `c.2` after it: `0` for the meeting point, `1` and `2` for what
the mirror pulse misses.

```lean
def PhyslibColdAtoms.Scattering.meet (c : Fin 2 × Fin 2) : Fin 3
```

Definition:

```lean
def meet (c : Fin 2 × Fin 2) : Fin 3 := if c.1 = c.2 then (if c.1 = 0 then 1 else 2) else 0
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.site`

The two momenta.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.site (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (i : Fin 2) : PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
def site (i : Fin 2) : Space3 := ![A.p, A.p'] i
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.kinetic`

The kinetic energy over `ħ`.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.kinetic (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (i : Fin 2) (κ : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def kinetic (i : Fin 2) (κ : Space3) : ℝ := A.c * ‖κ + A.site i‖ ^ 2
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.freq`

The frequency of the lasers, for resonance at `κ₀`.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.freq (A : PhyslibColdAtoms.Scattering.FlyingAtom) : ℝ
```

Definition:

```lean
noncomputable def freq : ℝ := A.kinetic 1 A.κ₀ - A.kinetic 0 A.κ₀
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.energy`

The energies in the frame that turns with the lasers.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.energy (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (i : Fin 2) (κ : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def energy (i : Fin 2) (κ : Space3) : ℝ := A.kinetic i κ - ![0, A.freq] i
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.detuning`

The detuning of the lasers for the momentum `κ`.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.detuning (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (κ : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def detuning (κ : Space3) : ℝ := A.energy 0 κ - A.energy 1 κ
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.velocity`

The velocity, `2c` times the momentum.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.velocity (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (i : Fin 2) (κ : PhyslibColdAtoms.Scattering.Space3) : PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def velocity (i : Fin 2) (κ : Space3) : Space3 := (2 * A.c) • (κ + A.site i)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.mirrorProfile`

The strength of the mirror pulse at the place `x = vT`.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.mirrorProfile (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (v : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def mirrorProfile (v : Space3) : ℝ := A.mirrorBeam.strength ((2 * A.c)⁻¹ • v)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.splitProfile`

The strength of the splitting pulse at the place `x = vT`.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.splitProfile (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (v : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def splitProfile (v : Space3) : ℝ := A.splitBeam.strength ((2 * A.c)⁻¹ • v)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.continuous_mirrorProfile`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.continuous_mirrorProfile
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) : Continuous A.mirrorProfile
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.continuous_splitProfile`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.continuous_splitProfile
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) : Continuous A.splitProfile
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.mirrorProfile_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.mirrorProfile_nonneg
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (v : PhyslibColdAtoms.Scattering.Space3) :
  0 ≤ A.mirrorProfile v
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.splitProfile_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.splitProfile_nonneg
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (v : PhyslibColdAtoms.Scattering.Space3) :
  0 ≤ A.splitProfile v
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.mirrorLaser`

The mirror pulse. Its beam is as wide in space as `2c` times the time of flight times the width of `mirrorBeam`.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.mirrorLaser (A : PhyslibColdAtoms.Scattering.FlyingAtom) :
  PhyslibColdAtoms.Scattering.Lasers (Fin 2) PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def mirrorLaser : Lasers (Fin 2) Space3 := beam A.energy A.mirror 0 A.mirrorProfile A.χ
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.splitLaser`

The splitting pulse, with the laser phase `φ`.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.splitLaser (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ : ℝ) : PhyslibColdAtoms.Scattering.Lasers (Fin 2) PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def splitLaser (φ : ℝ) : Lasers (Fin 2) Space3 :=
  beam A.energy A.split (A.mirror.duration + A.delay) A.splitProfile (φ + A.freq * A.delay)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.mirrorTurn`

What the mirror pulse does to an atom from the state `n`.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.mirrorTurn (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (n : Fin 2) : ℝ → PhyslibColdAtoms.Scattering.Space3 → Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def mirrorTurn (n : Fin 2) : ℝ → Space3 → Matrix (Fin 2) (Fin 2) ℂ :=
  beamMatrix A.energy A.mirror 0 A.mirrorProfile_nonneg A.χ (A.velocity n)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.splitTurn`

What the splitting pulse does to the part `c` of the atom.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.splitTurn (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ : ℝ) (c : Fin 2 × Fin 2) : ℝ → PhyslibColdAtoms.Scattering.Space3 → Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def splitTurn (φ : ℝ) (c : Fin 2 × Fin 2) : ℝ → Space3 → Matrix (Fin 2) (Fin 2) ℂ :=
  beamMatrix A.energy A.split (A.mirror.duration + A.delay) A.splitProfile_nonneg
    (φ + A.freq * A.delay) (fun κ => (1 / 2 : ℝ) • (A.velocity c.1 κ + A.velocity c.2 κ))
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.branches`

The three matrices of `BraggBeams.atom`, with the detuning from the kinetic energies.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.branches (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (t φ : ℝ) (κ : PhyslibColdAtoms.Scattering.Space3) : PhyslibColdAtoms.Scattering.Branches
```

Definition:

```lean
noncomputable def branches (t φ : ℝ) (κ : Space3) : Branches :=
  BraggBeams.atom A.split A.mirror A.splitBeam A.mirrorBeam A.χ A.c A.detuning A.p A.p' (t + A.delay) φ κ
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.continuous_energy`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.continuous_energy
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (i : Fin 2) : Continuous (A.energy i)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.continuous_velocity`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.continuous_velocity
  (A : PhyslibColdAtoms.Scattering.FlyingAtom) (i : Fin 2) : Continuous (A.velocity i)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.detuning_eq`

The detuning is the Doppler shift.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.detuning_eq (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (κ : PhyslibColdAtoms.Scattering.Space3) :
  A.detuning κ = inner ℝ κ ((2 * A.c) • (A.p - A.p')) + -inner ℝ A.κ₀ ((2 * A.c) • (A.p - A.p'))
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.mirror_flies`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.mirror_flies (A : PhyslibColdAtoms.Scattering.FlyingAtom) :
  A.mirrorLaser.Flies A.velocity
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.mirror_turns`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.mirror_turns (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (n : Fin 2) (σ₀ σ₁ : ℝ) : A.mirrorLaser.Turns (A.velocity n) σ₀ σ₁ (A.mirrorTurn n)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.split_turns`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.split_turns (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ : ℝ) (c : Fin 2 × Fin 2) (σ₀ σ₁ : ℝ) :
  (A.splitLaser φ).Turns (fun κ => (1 / 2) • (A.velocity c.1 κ + A.velocity c.2 κ)) σ₀ σ₁
    (A.splitTurn φ c)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.place_eq`

The strength at the place of a mean velocity.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.place_eq (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (m n : Fin 2) (κ : PhyslibColdAtoms.Scattering.Space3) :
  (2 * A.c)⁻¹ • (1 / 2) • (A.velocity m κ + A.velocity n κ) = κ + (1 / 2) • (A.site m + A.site n)
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.place_self`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.place_self (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (n : Fin 2) (κ : PhyslibColdAtoms.Scattering.Space3) : (2 * A.c)⁻¹ • A.velocity n κ = κ + A.site n
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.way`

What the two pulses do to the part of the atom that goes from `n` to `m` to `i`.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.way (A : PhyslibColdAtoms.Scattering.FlyingAtom) (φ σ ρ : ℝ)
  (κ : PhyslibColdAtoms.Scattering.Space3) (i n m : Fin 2) : ℂ
```

Definition:

```lean
noncomputable def way (φ σ ρ : ℝ) (κ : Space3) (i n m : Fin 2) : ℂ := A.splitTurn φ (n, m) ρ κ i m * A.mirrorTurn n σ κ m n
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.scale_congr`

Equal strengths give the same pulse.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.scale_congr (P : PhyslibQuantumMechanics.Bragg.PulseShape)
  {r r' : ℝ} (h : r = r') (h0 : 0 ≤ r) (h0' : 0 ≤ r') (Δ φ : ℝ) :
  (P.scale h0).matrix Δ φ P.duration = PhyslibColdAtoms.Scattering.wholePulse (P.scale h0') Δ φ
```

Hypotheses:

- `h : r = r'`
- `h0 : 0 ≤ r`
- `h0' : 0 ≤ r'`

### `PhyslibColdAtoms.Scattering.FlyingAtom.wholePulse_phase`

Another laser phase.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.wholePulse_phase
  (P : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ φ x : ℝ) (i m : Fin 2) :
  PhyslibColdAtoms.Scattering.wholePulse P Δ (φ + x) i m =
    PhyslibQuantumMechanics.Bragg.ph
        ((PhyslibColdAtoms.Scattering.halfSign m - PhyslibColdAtoms.Scattering.halfSign i) * x) *
      PhyslibColdAtoms.Scattering.wholePulse P Δ φ i m
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.way_eq`

The pulses after their ends.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.way_eq (A : PhyslibColdAtoms.Scattering.FlyingAtom) (φ : ℝ)
  {σ ρ : ℝ} (hσ : A.mirror.duration ≤ σ) (hρ : A.mirror.duration + A.delay + A.split.duration ≤ ρ)
  (κ : PhyslibColdAtoms.Scattering.Space3) (i n m : Fin 2) :
  A.way φ σ ρ κ i n m =
    PhyslibQuantumMechanics.Bragg.ph
          (PhyslibColdAtoms.Scattering.halfSign i * A.detuning κ *
            (A.mirror.duration + A.delay + A.split.duration)) *
        PhyslibQuantumMechanics.Bragg.ph
          (-(PhyslibColdAtoms.Scattering.halfSign m * A.detuning κ * A.delay)) *
      (PhyslibColdAtoms.Scattering.wholePulse (A.split.scale ⋯) (A.detuning κ)
          (φ + A.freq * A.delay) i m *
        PhyslibColdAtoms.Scattering.wholePulse (A.mirror.scale ⋯) (A.detuning κ) A.χ m n)
```

Hypotheses:

- `hσ : A.mirror.duration ≤ σ`
- `hρ : A.mirror.duration + A.delay + A.split.duration ≤ ρ`

### `PhyslibColdAtoms.Scattering.FlyingAtom.way_eq_model`

The same with the flight of the model.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.way_eq_model (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ : ℝ) {σ ρ : ℝ} (hσ : A.mirror.duration ≤ σ)
  (hρ : A.mirror.duration + A.delay + A.split.duration ≤ ρ) (t : ℝ)
  (κ : PhyslibColdAtoms.Scattering.Space3) (i n m : Fin 2) :
  A.way φ σ ρ κ i n m =
    PhyslibQuantumMechanics.Bragg.ph
        (PhyslibColdAtoms.Scattering.halfSign i * A.detuning κ *
                (A.mirror.duration + A.delay + A.split.duration) +
              (A.kinetic 0 κ + A.kinetic 1 κ) * A.delay / 2 -
            PhyslibColdAtoms.Scattering.halfSign i * A.freq * A.delay +
          t * (A.kinetic n κ + A.kinetic m κ)) *
      (PhyslibColdAtoms.Scattering.wholePulse (A.split.scale ⋯) (A.detuning κ) φ i m *
          (PhyslibColdAtoms.Scattering.energyPhase A.c (t + A.delay) ‖κ + A.site m‖ *
            PhyslibColdAtoms.Scattering.wholePulse (A.mirror.scale ⋯) (A.detuning κ) A.χ m n) *
        PhyslibQuantumMechanics.Bragg.ph (-(t * A.kinetic n κ)))
```

Hypotheses:

- `hσ : A.mirror.duration ≤ σ`
- `hρ : A.mirror.duration + A.delay + A.split.duration ≤ ρ`

### `PhyslibColdAtoms.Scattering.FlyingAtom.way_place`

**The parts of an atom at one place are one of the three matrices of the model**, up to a phase that all of them share. The flight `t` may be any.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.way_place (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ : ℝ) {σ ρ : ℝ} (hσ : A.mirror.duration ≤ σ)
  (hρ : A.mirror.duration + A.delay + A.split.duration ≤ ρ) (t : ℝ)
  (κ : PhyslibColdAtoms.Scattering.Space3) (i : Fin 2) (k : Fin 3) :
  ∃ γ,
    ‖γ‖ = 1 ∧
      ∀ (n : Fin 2),
        ∑ m with PhyslibColdAtoms.Scattering.meet (n, m) = k, A.way φ σ ρ κ i n m =
          γ * (A.branches t φ κ k i n * PhyslibQuantumMechanics.Bragg.ph (-(t * A.kinetic n κ)))
```

Hypotheses:

- `hσ : A.mirror.duration ≤ σ`
- `hρ : A.mirror.duration + A.delay + A.split.duration ≤ ρ`

### `PhyslibColdAtoms.Scattering.FlyingAtom.placeEnergy`

The sum of the energies before and after the mirror pulse, for each place.

```lean
def PhyslibColdAtoms.Scattering.FlyingAtom.placeEnergy (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (k : Fin 3) (κ : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def placeEnergy (k : Fin 3) (κ : Space3) : ℝ := A.energy 0 κ + A.energy 1 κ + ![0, 1, -1] k * A.detuning κ
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.energy_place`

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.energy_place (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (c : Fin 2 × Fin 2) (κ : PhyslibColdAtoms.Scattering.Space3) :
  A.energy c.1 κ + A.energy c.2 κ = A.placeEnergy (PhyslibColdAtoms.Scattering.meet c) κ
```

### `PhyslibColdAtoms.Scattering.FlyingAtom.placeEnergy_sub`

The energies of two places move apart evenly from one momentum to the next.

```lean
theorem PhyslibColdAtoms.Scattering.FlyingAtom.placeEnergy_sub (A : PhyslibColdAtoms.Scattering.FlyingAtom)
  (k l : Fin 3) (κ : PhyslibColdAtoms.Scattering.Space3) :
  A.placeEnergy k κ - A.placeEnergy l κ = (![0, 1, -1] k - ![0, 1, -1] l) * A.detuning κ
```

## B. The two atoms of a pair

### `PhyslibColdAtoms.Scattering.pairAt`

The amplitudes of a pair in the four combinations of states.

```lean
def PhyslibColdAtoms.Scattering.pairAt (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (f :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℂ)
  (t : ℝ)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  PhyslibQuantumMechanics.Bell.PairState
```

Definition:

```lean
noncomputable def pairAt (f : Fin 2 × Fin 2 → Both Space3 Space3 → ℂ) (t : ℝ) (κ : Both Space3 Space3) : PairState := fun n =>
  ph (-(t * A₁.kinetic n.1 κ.fst)) * ph (-(t * A₂.kinetic n.2 κ.snd)) * f n κ
```

### `PhyslibColdAtoms.Scattering.modelCount`

**What the detectors see of a pair with the momenta `κ` in the model of `BraggBeams`**, a time `t` after the collision.

```lean
def PhyslibColdAtoms.Scattering.modelCount (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) (φ₁ φ₂ : ℝ)
  (f :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℂ)
  (t : ℝ) (i j : Fin 2)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ℝ
```

Definition:

```lean
noncomputable def modelCount (φ₁ φ₂ : ℝ) (f : Fin 2 × Fin 2 → Both Space3 Space3 → ℂ) (t : ℝ) (i j : Fin 2) (κ : Both Space3 Space3) : ℝ :=
  branchProb (A₁.branches t φ₁ κ.fst) (A₂.branches t φ₂ κ.snd) (pairAt A₁ A₂ f t κ) i j
```

### `PhyslibColdAtoms.Scattering.sum_places_eq`

**The parts of a pair, place by place, are what the model says**, at any time `t` of the mirror pulses.

```lean
theorem PhyslibColdAtoms.Scattering.sum_places_eq {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  (φ₁ φ₂ : ℝ) {σ ρ : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
  (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ)
  (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ)
  (f :
    Fin 2 × Fin 2 →
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3 →
        ℂ)
  (t : ℝ) (i j : Fin 2)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ∑ l,
      ‖∑ c with
            (PhyslibColdAtoms.Scattering.meet (c.1.1, c.2.1),
                PhyslibColdAtoms.Scattering.meet (c.1.2, c.2.2)) =
              l,
            A₁.way φ₁ σ ρ (WithLp.fst κ) i c.1.1 c.2.1 *
                A₂.way φ₂ σ ρ (WithLp.snd κ) j c.1.2 c.2.2 *
              f c.1 κ‖ ^
        2 =
    PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ f t i j κ
```

Hypotheses:

- `h₁ : A₁.mirror.duration ≤ σ`
- `h₂ : A₂.mirror.duration ≤ σ`
- `k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ`
- `k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ`

### `PhyslibColdAtoms.Scattering.pairMirror`

The mirror pulses of both atoms.

```lean
def PhyslibColdAtoms.Scattering.pairMirror (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) :
  PhyslibColdAtoms.Scattering.Lasers (Fin 2 × Fin 2)
    (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3)
```

Definition:

```lean
noncomputable def pairMirror : Lasers (Fin 2 × Fin 2) (Both Space3 Space3) := pairLasers A₁.mirrorLaser A₂.mirrorLaser
```

### `PhyslibColdAtoms.Scattering.pairSplit`

The splitting pulses of both atoms, with their laser phases.

```lean
def PhyslibColdAtoms.Scattering.pairSplit (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom) (φ₁ φ₂ : ℝ) :
  PhyslibColdAtoms.Scattering.Lasers (Fin 2 × Fin 2)
    (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3)
```

Definition:

```lean
noncomputable def pairSplit (φ₁ φ₂ : ℝ) : Lasers (Fin 2 × Fin 2) (Both Space3 Space3) := pairLasers (A₁.splitLaser φ₁) (A₂.splitLaser φ₂)
```

### `PhyslibColdAtoms.Scattering.PairFlight`

**The two atoms of a pair fly through their pulses.** `a` are the four amplitudes, without their free phases, during the mirror pulses, which start at the time `t`
after the collision and are over within `σ`. `b` are the amplitudes during the splitting pulses, which come between the times `2t + ρ₀` and `2t + ρ₁`. Before and
between the pulses the atoms fly freely.

```lean
structure PhyslibColdAtoms.Scattering.PairFlight (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (t σ ρ₀ ρ₁ φ₁ φ₂ : ℝ)
  (a b :
    ℝ →
      Fin 2 × Fin 2 →
        ↥(PhyslibColdAtoms.Scattering.Packet
            (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3))) :
  Prop
```

Definition:

```lean
structure PairFlight (t σ ρ₀ ρ₁ φ₁ φ₂ : ℝ) (a b : ℝ → Fin 2 × Fin 2 → Packet (Both Space3 Space3)) : Prop where
  mirror : (pairMirror A₁ A₂).Moves t 0 σ a
  split : (pairSplit A₁ A₂ φ₁ φ₂).Moves (2 * t) ρ₀ ρ₁ b
  flight : ∀ n, b ρ₀ n = mult (fun κ => ph (-(t * (pairMirror A₁ A₂).energy n κ))) (a σ n)
```

### `PhyslibColdAtoms.Scattering.pairVelocity`

The velocities of both atoms.

```lean
def PhyslibColdAtoms.Scattering.pairVelocity (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (i : Fin 2 × Fin 2)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
    PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable def pairVelocity (i : Fin 2 × Fin 2) (κ : Both Space3 Space3) : Both Space3 Space3 := WithLp.toLp 2 (A₁.velocity i.1 κ.fst, A₂.velocity i.2 κ.snd)
```

### `PhyslibColdAtoms.Scattering.pairMirrorTurn`

What the mirror pulses do to a pair from the states `c`.

```lean
def PhyslibColdAtoms.Scattering.pairMirrorTurn (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (c : Fin 2 × Fin 2) (s : ℝ)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
```

Definition:

```lean
noncomputable def pairMirrorTurn (c : Fin 2 × Fin 2) (s : ℝ) (κ : Both Space3 Space3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j => A₁.mirrorTurn c.1 s κ.fst i.1 j.1 * A₂.mirrorTurn c.2 s κ.snd i.2 j.2
```

### `PhyslibColdAtoms.Scattering.pairSplitTurn`

What the splitting pulses do to the part of a pair that goes from `c.1` to `c.2`.

```lean
def PhyslibColdAtoms.Scattering.pairSplitTurn (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (φ₁ φ₂ : ℝ) (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2) (s : ℝ)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
```

Definition:

```lean
noncomputable def pairSplitTurn (φ₁ φ₂ : ℝ) (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) (s : ℝ) (κ : Both Space3 Space3) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun i j => A₁.splitTurn φ₁ (c.1.1, c.2.1) s κ.fst i.1 j.1 * A₂.splitTurn φ₂ (c.1.2, c.2.2) s κ.snd i.2 j.2
```

### `PhyslibColdAtoms.Scattering.pairMirror_turns`

```lean
theorem PhyslibColdAtoms.Scattering.pairMirror_turns {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  (c : Fin 2 × Fin 2) (σ₀ σ₁ : ℝ) :
  (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).Turns
    (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ c) σ₀ σ₁
    (PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ c)
```

### `PhyslibColdAtoms.Scattering.pairSplit_turns`

```lean
theorem PhyslibColdAtoms.Scattering.pairSplit_turns {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  (φ₁ φ₂ : ℝ) (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2) (σ₀ σ₁ : ℝ) :
  (PhyslibColdAtoms.Scattering.pairSplit A₁ A₂ φ₁ φ₂).Turns
    (fun κ =>
      (1 / 2) •
        (PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ c.1 κ +
          PhyslibColdAtoms.Scattering.pairVelocity A₁ A₂ c.2 κ))
    σ₀ σ₁ (PhyslibColdAtoms.Scattering.pairSplitTurn A₁ A₂ φ₁ φ₂ c)
```

### `PhyslibColdAtoms.Scattering.pair_one`

```lean
theorem PhyslibColdAtoms.Scattering.pair_one (x y : Fin 2 × Fin 2) : 1 x.1 y.1 * 1 x.2 y.2 = 1 x y
```

### `PhyslibColdAtoms.Scattering.pairMirrorTurn_start`

```lean
theorem PhyslibColdAtoms.Scattering.pairMirrorTurn_start {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  (c : Fin 2 × Fin 2)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ c 0 κ = 1
```

### `PhyslibColdAtoms.Scattering.pairSplitTurn_start`

```lean
theorem PhyslibColdAtoms.Scattering.pairSplitTurn_start {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  {φ₁ φ₂ ρ₀ : ℝ} (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
  (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.pairSplitTurn A₁ A₂ φ₁ φ₂ c ρ₀ κ = 1
```

Hypotheses:

- `j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay`
- `j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay`

### `PhyslibColdAtoms.Scattering.pairMeet`

The place of a pair: the places of both atoms.

```lean
def PhyslibColdAtoms.Scattering.pairMeet (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2) : Fin 3 × Fin 3
```

Definition:

```lean
def pairMeet (c : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : Fin 3 × Fin 3 := (meet (c.1.1, c.2.1), meet (c.1.2, c.2.2))
```

### `PhyslibColdAtoms.Scattering.sum_countIn_places`

**The parts of a pair, counted place by place, are what the model says.**

```lean
theorem PhyslibColdAtoms.Scattering.sum_countIn_places {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  (φ₁ φ₂ : ℝ) {σ ρ₀ ρ₁ : ℝ} (T0 : 0 ≤ σ) (R0 : ρ₀ ≤ ρ₁) (h₁ : A₁.mirror.duration ≤ σ)
  (h₂ : A₂.mirror.duration ≤ σ) (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ₁)
  (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ₁)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D) (i j : Fin 2) (τ : ℝ) :
  ∑ l,
      PhyslibColdAtoms.Scattering.countIn D
        (∑ c with PhyslibColdAtoms.Scattering.pairMeet c = l,
          PhyslibColdAtoms.Scattering.pathPart
            (fun j => PhyslibColdAtoms.Scattering.pairMirrorTurn A₁ A₂ j σ)
            (fun c => PhyslibColdAtoms.Scattering.pairSplitTurn A₁ A₂ φ₁ φ₂ c ρ₁) f (i, j) c) =
    ∫ (κ :
      PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3) in
      D, PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) τ i j κ
```

Hypotheses:

- `T0 : 0 ≤ σ`
- `R0 : ρ₀ ≤ ρ₁`
- `h₁ : A₁.mirror.duration ≤ σ`
- `h₂ : A₂.mirror.duration ≤ σ`
- `k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ₁`
- `k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ₁`
- `mD : MeasurableSet D`

### `PhyslibColdAtoms.Scattering.placePhase`

The phase of all paths that end at the place `l`.

```lean
def PhyslibColdAtoms.Scattering.placePhase (A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom)
  (l : Fin 3 × Fin 3)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  ℝ
```

Definition:

```lean
noncomputable def placePhase (l : Fin 3 × Fin 3) (κ : Both Space3 Space3) : ℝ := A₁.placeEnergy l.1 κ.fst + A₂.placeEnergy l.2 κ.snd
```

### `PhyslibColdAtoms.Scattering.measurable_placePhase`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_placePhase {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  (l : Fin 3 × Fin 3) : Measurable (PhyslibColdAtoms.Scattering.placePhase A₁ A₂ l)
```

### `PhyslibColdAtoms.Scattering.pair_energy_eq`

```lean
theorem PhyslibColdAtoms.Scattering.pair_energy_eq {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  (c : (Fin 2 × Fin 2) × Fin 2 × Fin 2)
  (κ :
    PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
      PhyslibColdAtoms.Scattering.Space3) :
  (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 κ +
      (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 κ =
    PhyslibColdAtoms.Scattering.placePhase A₁ A₂ (PhyslibColdAtoms.Scattering.pairMeet c) κ
```

### `PhyslibColdAtoms.Scattering.sum_paths_eq`

The paths of a pair, place by place.

```lean
theorem PhyslibColdAtoms.Scattering.sum_paths_eq {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} (t : ℝ)
  (X :
    (Fin 2 × Fin 2) × Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3))) :
  ∑ c,
      (PhyslibColdAtoms.Scattering.mult fun κ =>
          PhyslibQuantumMechanics.Bragg.ph
            (-(t *
                ((PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.1 κ +
                  (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy c.2 κ))))
        (X c) =
    ∑ l,
      (PhyslibColdAtoms.Scattering.mult fun κ =>
          PhyslibQuantumMechanics.Bragg.ph
            (-(t * PhyslibColdAtoms.Scattering.placePhase A₁ A₂ l κ)))
        (∑ c with PhyslibColdAtoms.Scattering.pairMeet c = l, X c)
```

### `PhyslibColdAtoms.Scattering.places_apart`

The energies at two places part with at least the velocity `w₀`.

```lean
theorem PhyslibColdAtoms.Scattering.places_apart {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom} {w₀ : ℝ}
  (h₁ : w₀ ≤ 2 * A₁.c * ‖A₁.p - A₁.p'‖) (h₂ : w₀ ≤ 2 * A₂.c * ‖A₂.p - A₂.p'‖) (l l' : Fin 3 × Fin 3)
  (hl : l ≠ l') :
  ∃ w,
    w₀ ≤ ‖w‖ ∧
      ∃ e,
        ∀
          (κ :
            PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
              PhyslibColdAtoms.Scattering.Space3),
          PhyslibColdAtoms.Scattering.placePhase A₁ A₂ l κ -
              PhyslibColdAtoms.Scattering.placePhase A₁ A₂ l' κ =
            inner ℝ κ w + e
```

Hypotheses:

- `h₁ : w₀ ≤ 2 * A₁.c * ‖A₁.p - A₁.p'‖`
- `h₂ : w₀ ≤ 2 * A₂.c * ‖A₂.p - A₂.p'‖`
- `hl : l ≠ l'`

### `PhyslibColdAtoms.Scattering.tendsto_pair_counts`

**The counts of the model follow from the equation of motion.** The amplitudes before the pulses are `e^{-itE}f` with fixed momenta `f`, as they are long after a collision.
Then the number of pairs with momenta in `D` and the outcome `(i, j)` settles to the one of the model: each path sees the beam at its own place, and what the mirror pulses miss
doesn't interfere with the rest.

```lean
theorem PhyslibColdAtoms.Scattering.tendsto_pair_counts {A₁ A₂ : PhyslibColdAtoms.Scattering.FlyingAtom}
  (n₁ : A₁.p ≠ A₁.p') (n₂ : A₂.p ≠ A₂.p') {B : ℝ}
  (hB :
    ∀ (κ : PhyslibColdAtoms.Scattering.Space3),
      A₁.mirrorBeam.strength κ ≤ B ∧
        A₁.splitBeam.strength κ ≤ B ∧ A₂.mirrorBeam.strength κ ≤ B ∧ A₂.splitBeam.strength κ ≤ B)
  {φ₁ φ₂ σ ρ₀ ρ₁ : ℝ} (h₁ : A₁.mirror.duration ≤ σ) (h₂ : A₂.mirror.duration ≤ σ)
  (j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay) (j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay)
  (k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ₁)
  (k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ₁)
  (f :
    Fin 2 × Fin 2 →
      ↥(PhyslibColdAtoms.Scattering.Packet
          (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
            PhyslibColdAtoms.Scattering.Space3)))
  {t : ℕ → ℝ} (ht : Filter.Tendsto t Filter.atTop Filter.atTop)
  {a b :
    ℕ →
      ℝ →
        Fin 2 × Fin 2 →
          ↥(PhyslibColdAtoms.Scattering.Packet
              (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
                PhyslibColdAtoms.Scattering.Space3))}
  (h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n))
  (start :
    Filter.Tendsto
      (fun n =>
        ‖a n 0 - fun i =>
            (PhyslibColdAtoms.Scattering.mult fun κ =>
                PhyslibQuantumMechanics.Bragg.ph
                  (-(t n * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ)))
              (f i)‖)
      Filter.atTop (nhds 0))
  {D :
    Set
      (PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
        PhyslibColdAtoms.Scattering.Space3)}
  (mD : MeasurableSet D) (i j : Fin 2) (τ : ℝ) :
  Filter.Tendsto (fun n => PhyslibColdAtoms.Scattering.countIn D (b n ρ₁ (i, j))) Filter.atTop
    (nhds
      (∫ (κ :
        PhyslibColdAtoms.Scattering.Both PhyslibColdAtoms.Scattering.Space3
          PhyslibColdAtoms.Scattering.Space3) in
        D, PhyslibColdAtoms.Scattering.modelCount A₁ A₂ φ₁ φ₂ (fun n => ↑↑(f n)) τ i j κ))
```

Hypotheses:

- `n₁ : A₁.p ≠ A₁.p'`
- `n₂ : A₂.p ≠ A₂.p'`
- `hB : ∀ (κ : PhyslibColdAtoms.Scattering.Space3), A₁.mirrorBeam.strength κ ≤ B ∧ A₁.splitBeam.strength κ ≤ B ∧ A₂.mirrorBeam.strength κ ≤ B ∧ A₂.splitBeam.strength κ ≤ B`
- `h₁ : A₁.mirror.duration ≤ σ`
- `h₂ : A₂.mirror.duration ≤ σ`
- `j₁ : ρ₀ ≤ A₁.mirror.duration + A₁.delay`
- `j₂ : ρ₀ ≤ A₂.mirror.duration + A₂.delay`
- `k₁ : A₁.mirror.duration + A₁.delay + A₁.split.duration ≤ ρ₁`
- `k₂ : A₂.mirror.duration + A₂.delay + A₂.split.duration ≤ ρ₁`
- `ht : Filter.Tendsto t Filter.atTop Filter.atTop`
- `h : ∀ (n : ℕ), PhyslibColdAtoms.Scattering.PairFlight A₁ A₂ (t n) σ ρ₀ ρ₁ φ₁ φ₂ (a n) (b n)`
- `start : Filter.Tendsto (fun n => ‖a n 0 - fun i => (PhyslibColdAtoms.Scattering.mult fun κ => PhyslibQuantumMechanics.Bragg.ph (-(t n * (PhyslibColdAtoms.Scattering.pairMirror A₁ A₂).energy i κ))) (f i)‖) Filter.atTop (nhds 0)`
- `mD : MeasurableSet D`
