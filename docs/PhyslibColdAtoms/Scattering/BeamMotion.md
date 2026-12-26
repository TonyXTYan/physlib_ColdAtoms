# The equation of motion of an atom in a pulsed laser beam

Module `PhyslibColdAtoms.Scattering.BeamMotion`, source [`PhyslibColdAtoms/Scattering/BeamMotion.lean`](../../../PhyslibColdAtoms/Scattering/BeamMotion.lean).

## Overview

A laser beam that takes an atom from one of two momentum states to the other, with any pulse shape in time and any continuous profile in space. For an atom at a known place it does
what the pulse matrix of `physlib_QuantumMechanics` says, with the strength at this place.

## Key results

* `cutPulse`, `cutPulse_matrix` : the first part of a pulse.
* `beam` : the lasers. They are off before and after the pulse.
* `beamMatrix`, `beam_turns` : **the matrices of the pulse solve the equation of motion of an atom at a known place**, before, during and after the pulse.

## Hypotheses

Two momentum states. The laser frequency is constant during the pulse, and the laser phase and the pulse shape are the same everywhere in the beam.

## A. A pulse that is cut off early

### `PhyslibColdAtoms.Scattering.cutPulse`

The first part of a pulse, up to the time `τ`.

```lean
def PhyslibColdAtoms.Scattering.cutPulse (P : PhyslibQuantumMechanics.Bragg.PulseShape) {τ : ℝ}
  (hτ : 0 ≤ τ) : PhyslibQuantumMechanics.Bragg.PulseShape
```

Definition:

```lean
def cutPulse (P : PulseShape) {τ : ℝ} (hτ : 0 ≤ τ) : PulseShape := ⟨τ, P.strength, hτ, P.cont, P.nonneg⟩
```

### `PhyslibColdAtoms.Scattering.cutPulse_matrix`

Up to there it is the same pulse.

```lean
theorem PhyslibColdAtoms.Scattering.cutPulse_matrix (P : PhyslibQuantumMechanics.Bragg.PulseShape) {τ : ℝ}
  (hτ : τ ∈ Set.Icc 0 P.duration) (Δ φ : ℝ) :
  P.matrix Δ φ τ =
    PhyslibColdAtoms.Scattering.wholePulse (PhyslibColdAtoms.Scattering.cutPulse P ⋯) Δ φ
```

Hypotheses:

- `hτ : τ ∈ Set.Icc 0 P.duration`

### `PhyslibColdAtoms.Scattering.continuous_matrix_scale`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_matrix_scale.{u_1} {α : Type u_1} [TopologicalSpace α]
  (P : PhyslibQuantumMechanics.Bragg.PulseShape) {r Δ : α → ℝ} (cr : Continuous r)
  (r0 : ∀ (a : α), 0 ≤ r a) (cΔ : Continuous Δ) (φ : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 P.duration)
  (i j : Fin 2) : Continuous fun a => (P.scale ⋯).matrix (Δ a) φ τ i j
```

Hypotheses:

- `cr : Continuous r`
- `r0 : ∀ (a : α), 0 ≤ r a`
- `cΔ : Continuous Δ`
- `hτ : τ ∈ Set.Icc 0 P.duration`

## B. One atom

### `PhyslibColdAtoms.Scattering.halfSign`

Half of the detuning goes to each state.

```lean
def PhyslibColdAtoms.Scattering.halfSign : Fin 2 → ℝ
```

Definition:

```lean
noncomputable def halfSign : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]
```

### `PhyslibColdAtoms.Scattering.beam`

**A laser beam with the pulse shape `P`**, switched on at the time `s₀`. It takes an atom from one of two states to the other. `energy` are the energies of the two states over
`ħ`, in the frame that turns with the lasers. `g v` is the strength at the place `x = vT`, and `φ` the laser phase.

```lean
def PhyslibColdAtoms.Scattering.beam.{u_1} {S : Type u_1} (energy : Fin 2 → S → ℝ)
  (P : PhyslibQuantumMechanics.Bragg.PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) :
  PhyslibColdAtoms.Scattering.Lasers (Fin 2) S
```

Definition:

```lean
noncomputable def beam (energy : Fin 2 → S → ℝ) (P : PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) : Lasers (Fin 2) S where
  energy := energy
  strength i j s := !![0, ph (-φ); ph φ, 0] i j * ((if s ∈ Ico s₀ (s₀ + P.duration) then P.strength (s - s₀) / 2 else 0 : ℝ) : ℂ)
  profile _ _ v := g v
```

### `PhyslibColdAtoms.Scattering.beam_diagonal`

A beam never leaves an atom in its state and only changes its phase.

```lean
theorem PhyslibColdAtoms.Scattering.beam_diagonal.{u_1} {S : Type u_1} (energy : Fin 2 → S → ℝ)
  (P : PhyslibQuantumMechanics.Bragg.PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) (i : Fin 2) (s : ℝ) :
  (PhyslibColdAtoms.Scattering.beam energy P s₀ g φ).strength i i s = 0
```

### `PhyslibColdAtoms.Scattering.pulseTime`

The time in the pulse.

```lean
def PhyslibColdAtoms.Scattering.pulseTime (P : PhyslibQuantumMechanics.Bragg.PulseShape) (s₀ s : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pulseTime (P : PulseShape) (s₀ s : ℝ) : ℝ := max 0 (min (s - s₀) P.duration)
```

### `PhyslibColdAtoms.Scattering.pulseTime_mem`

```lean
theorem PhyslibColdAtoms.Scattering.pulseTime_mem (P : PhyslibQuantumMechanics.Bragg.PulseShape)
  (s₀ s : ℝ) : PhyslibColdAtoms.Scattering.pulseTime P s₀ s ∈ Set.Icc 0 P.duration
```

### `PhyslibColdAtoms.Scattering.beamMatrix`

What the beam does to an atom at the place `u κ`: the matrix of the pulse with the strength there, in the frame of the amplitudes without their free phases.

```lean
def PhyslibColdAtoms.Scattering.beamMatrix.{u_1} {S : Type u_1} (energy : Fin 2 → S → ℝ)
  (P : PhyslibQuantumMechanics.Bragg.PulseShape) (s₀ : ℝ) {g : S → ℝ} (g0 : ∀ (v : S), 0 ≤ g v)
  (φ : ℝ) (u : S → S) (s : ℝ) (κ : S) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def beamMatrix (energy : Fin 2 → S → ℝ) (P : PulseShape) (s₀ : ℝ) {g : S → ℝ} (g0 : ∀ v, 0 ≤ g v) (φ : ℝ) (u : S → S) (s : ℝ) (κ : S) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ph (halfSign i * (energy 0 κ - energy 1 κ) * (s₀ + pulseTime P s₀ s)) *
    (P.scale (g0 (u κ))).matrix (energy 0 κ - energy 1 κ) φ (pulseTime P s₀ s) i j * ph (-(halfSign j * (energy 0 κ - energy 1 κ) * s₀))
```

### `PhyslibColdAtoms.Scattering.beam_regular`

```lean
theorem PhyslibColdAtoms.Scattering.beam_regular.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  {energy : Fin 2 → S → ℝ} {P : PhyslibQuantumMechanics.Bragg.PulseShape} {s₀ : ℝ} {g : S → ℝ}
  {φ : ℝ} (cE : ∀ (i : Fin 2), Continuous (energy i)) (cg : Continuous g) (g0 : ∀ (v : S), 0 ≤ g v)
  {B : ℝ} (hB : ∀ (v : S), g v ≤ B) :
  ∃ A, 0 ≤ A ∧ (PhyslibColdAtoms.Scattering.beam energy P s₀ g φ).Regular A B
```

Hypotheses:

- `cE : ∀ (i : Fin 2), Continuous (energy i)`
- `cg : Continuous g`
- `g0 : ∀ (v : S), 0 ≤ g v`
- `hB : ∀ (v : S), g v ≤ B`

### `PhyslibColdAtoms.Scattering.beamMatrix_start`

Before the pulse nothing has happened.

```lean
theorem PhyslibColdAtoms.Scattering.beamMatrix_start.{u_1} {S : Type u_1} {energy : Fin 2 → S → ℝ}
  {P : PhyslibQuantumMechanics.Bragg.PulseShape} {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} {u : S → S}
  (g0 : ∀ (v : S), 0 ≤ g v) {s : ℝ} (hs : s ≤ s₀) (κ : S) :
  PhyslibColdAtoms.Scattering.beamMatrix energy P s₀ g0 φ u s κ = 1
```

Hypotheses:

- `g0 : ∀ (v : S), 0 ≤ g v`
- `hs : s ≤ s₀`

### `PhyslibColdAtoms.Scattering.hasDerivAt_entry`

One entry of the pulse solves the Schrödinger equation.

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_entry (P : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ φ : ℝ) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 P.duration) (i j : Fin 2) :
  HasDerivAt (fun τ => P.matrix Δ φ τ i j)
    (-Complex.I *
      (↑(PhyslibColdAtoms.Scattering.halfSign i) * ↑Δ * P.matrix Δ φ τ i j +
        ∑ k,
          !![0, PhyslibQuantumMechanics.Bragg.ph (-φ); PhyslibQuantumMechanics.Bragg.ph φ, 0] i k *
              ↑(P.strength τ / 2) *
            P.matrix Δ φ τ k j))
    τ
```

Hypotheses:

- `hτ : τ ∈ Set.Icc 0 P.duration`

### `PhyslibColdAtoms.Scattering.beam_turns`

**A beam acts on an atom at a known place as a pulse** with the strength there, and with the detuning `E₀ - E₁`.

```lean
theorem PhyslibColdAtoms.Scattering.beam_turns.{u_1} {S : Type u_1} [NormedAddCommGroup S]
  [MeasurableSpace S] [BorelSpace S] {energy : Fin 2 → S → ℝ}
  {P : PhyslibQuantumMechanics.Bragg.PulseShape} {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} {u : S → S}
  (cE : ∀ (i : Fin 2), Continuous (energy i)) (cg : Continuous g) (g0 : ∀ (v : S), 0 ≤ g v)
  (cu : Continuous u) (σ₀ σ₁ : ℝ) :
  (PhyslibColdAtoms.Scattering.beam energy P s₀ g φ).Turns u σ₀ σ₁
    (PhyslibColdAtoms.Scattering.beamMatrix energy P s₀ g0 φ u)
```

Hypotheses:

- `[BorelSpace S]`
- `cE : ∀ (i : Fin 2), Continuous (energy i)`
- `cg : Continuous g`
- `g0 : ∀ (v : S), 0 ≤ g v`
- `cu : Continuous u`
