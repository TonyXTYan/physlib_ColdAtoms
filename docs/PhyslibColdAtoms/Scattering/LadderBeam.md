# A laser beam that reaches a whole ladder of momentum states

Module `PhyslibColdAtoms.Scattering.LadderBeam`, source [`PhyslibColdAtoms/Scattering/LadderBeam.lean`](../../../PhyslibColdAtoms/Scattering/LadderBeam.lean).

## Overview

Bragg beams give an atom the momentum `p' - p` in each step, so they connect not only the momenta `κ + p` and `κ + p'`, but all `κ + p + n(p' - p)` with an integer rung `n`. The two states of the
experiment are the rungs `0` and `1`. This file writes the equation of motion for the two states and any finite set of further rungs. It solves it exactly for quiet lasers, which send atoms to the further
rungs but never act on them there.

## Key results

* `ladder` : **the lasers on a ladder**, with the same strength for each step up or down.
* `Lasers.quiet` : the same lasers without an effect on the atoms that went astray.
* `Lasers.stray` : the amplitudes that go astray, as a time integral over the pulse.
* `Lasers.quiet_turns`, `ladder_turns` : **the matrix of quiet lasers at a known place**: the pulse matrix for the two states, and the stray amplitudes.
* `switched_ladder` : the lasers are switched on and off, so the equation of motion has solutions.

## Hypotheses

Finitely many further rungs. Each step has the same strength and the same beam, as for Bragg beams that are far from the atomic resonance.

## A. Two states and the others

### `PhyslibColdAtoms.Scattering.Lasers.two`

The lasers without the other states.

```lean
def PhyslibColdAtoms.Scattering.Lasers.two.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  (L : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) S) :
  PhyslibColdAtoms.Scattering.Lasers (Fin 2) S
```

Definition:

```lean
def two (L : Lasers (Fin 2 ⊕ ρ) S) : Lasers (Fin 2) S := ⟨fun i => L.energy (.inl i), fun i j => L.strength (.inl i) (.inl j), fun i j => L.profile (.inl i) (.inl j)⟩
```

### `PhyslibColdAtoms.Scattering.Lasers.quiet`

Lasers that let an atom go to the other states, but never act on it there.

```lean
def PhyslibColdAtoms.Scattering.Lasers.quiet.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  (L : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) S) :
  PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) S
```

Definition:

```lean
def quiet (L : Lasers (Fin 2 ⊕ ρ) S) : Lasers (Fin 2 ⊕ ρ) S := ⟨L.energy, fun i j s => j.elim (fun _ => L.strength i j s) fun _ => 0, L.profile⟩
```

### `PhyslibColdAtoms.Scattering.Lasers.Regular.quiet`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Regular.quiet.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  {ρ : Type u_2} {L : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) S} {A B : ℝ}
  (h : L.Regular A B) (hA : 0 ≤ A) : L.quiet.Regular A B
```

Hypotheses:

- `h : L.Regular A B`
- `hA : 0 ≤ A`

### `PhyslibColdAtoms.Scattering.Lasers.Regular.two`

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Regular.two.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  {ρ : Type u_2} {L : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) S} {A B : ℝ}
  (h : L.Regular A B) : L.two.Regular A B
```

Hypotheses:

- `h : L.Regular A B`

### `PhyslibColdAtoms.Scattering.Lasers.strayRate`

The rate at which an atom at the place `u κ` goes from the two states to the state `q`.

```lean
def PhyslibColdAtoms.Scattering.Lasers.strayRate.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  (L : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) S) (u : S → S) (σ₀ σ₁ : ℝ)
  (W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ) (q : ρ) (b : Fin 2) (κ : S) (r : ℝ) : ℂ
```

Definition:

```lean
noncomputable def strayRate (L : Lasers (Fin 2 ⊕ ρ) S) (u : S → S) (σ₀ σ₁ : ℝ) (W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ) (q : ρ) (b : Fin 2) (κ : S) (r : ℝ) : ℂ :=
  ∑ a, L.strength (.inr q) (.inl a) r * (L.profile (.inr q) (.inl a) (u κ) * ph (r * (L.energy (.inr q) κ - L.energy (.inl a) κ)) * W (max σ₀ (min r σ₁)) κ a b)
```

### `PhyslibColdAtoms.Scattering.Lasers.stray`

**The amplitude of the atoms that went to the state `q`.**

```lean
def PhyslibColdAtoms.Scattering.Lasers.stray.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  (L : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) S) (u : S → S) (σ₀ σ₁ : ℝ)
  (W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ) (q : ρ) (b : Fin 2) (s : ℝ) (κ : S) : ℂ
```

Definition:

```lean
noncomputable def stray (L : Lasers (Fin 2 ⊕ ρ) S) (u : S → S) (σ₀ σ₁ : ℝ) (W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ) (q : ρ) (b : Fin 2) (s : ℝ) (κ : S) : ℂ :=
  -Complex.I * ∫ r in σ₀..s, L.strayRate u σ₀ σ₁ W q b κ r
```

### `PhyslibColdAtoms.Scattering.Lasers.spread`

The matrix of the two states and what goes to the others.

```lean
def PhyslibColdAtoms.Scattering.Lasers.spread.{u_1, u_2} {S : Type u_1} {ρ : Type u_2} [DecidableEq ρ]
  (L : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) S) (u : S → S) (σ₀ σ₁ : ℝ)
  (W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) (κ : S) : Matrix (Fin 2 ⊕ ρ) (Fin 2 ⊕ ρ) ℂ
```

Definition:

```lean
noncomputable def spread [DecidableEq ρ] (L : Lasers (Fin 2 ⊕ ρ) S) (u : S → S) (σ₀ σ₁ : ℝ) (W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ) (κ : S) :
    Matrix (Fin 2 ⊕ ρ) (Fin 2 ⊕ ρ) ℂ := Matrix.fromBlocks (W s κ) 0 (Matrix.of fun q b => L.stray u σ₀ σ₁ W q b s κ) 1
```

### `PhyslibColdAtoms.Scattering.Lasers.quiet_turns`

**The quiet lasers at a known place**: the two states turn as without the others.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.quiet_turns.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [MeasurableSpace S] [BorelSpace S] {ρ : Type u_2} [Fintype ρ] [DecidableEq ρ]
  {L : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) S} {A B : ℝ} {u : S → S} {σ₀ σ₁ : ℝ}
  {W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ} (hL : L.Regular A B) (hA : 0 ≤ A) (cu : Measurable u)
  (h01 : σ₀ ≤ σ₁) (ms : ∀ (i j : Fin 2 ⊕ ρ), Measurable (L.strength i j))
  (rs : ∀ (i j : Fin 2 ⊕ ρ) (s : ℝ), ContinuousWithinAt (L.strength i j) (Set.Ici s) s)
  (h : L.two.Turns u σ₀ σ₁ W) : L.quiet.Turns u σ₀ σ₁ (L.spread u σ₀ σ₁ W)
```

Hypotheses:

- `[BorelSpace S]`
- `hL : L.Regular A B`
- `hA : 0 ≤ A`
- `cu : Measurable u`
- `h01 : σ₀ ≤ σ₁`
- `ms : ∀ (i j : Fin 2 ⊕ ρ), Measurable (L.strength i j)`
- `rs : ∀ (i j : Fin 2 ⊕ ρ) (s : ℝ), ContinuousWithinAt (L.strength i j) (Set.Ici s) s`
- `h : L.two.Turns u σ₀ σ₁ W`

### `PhyslibColdAtoms.Scattering.Lasers.spread_start`

At the start no atom has gone astray.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.spread_start.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  [DecidableEq ρ] {L : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) S} {u : S → S} {σ₀ σ₁ : ℝ}
  {W : ℝ → S → Matrix (Fin 2) (Fin 2) ℂ} (h : ∀ (κ : S), W σ₀ κ = 1) (κ : S) :
  L.spread u σ₀ σ₁ W σ₀ κ = 1
```

Hypotheses:

- `h : ∀ (κ : S), W σ₀ κ = 1`

## B. The ladder

### `PhyslibColdAtoms.Scattering.hop`

The laser phase of a step from the rung `n` to the rung `m`, zero for all but neighbours.

```lean
def PhyslibColdAtoms.Scattering.hop (φ : ℝ) (m n : ℤ) : ℂ
```

Definition:

```lean
noncomputable def hop (φ : ℝ) (m n : ℤ) : ℂ := if m = n + 1 then ph φ else if n = m + 1 then ph (-φ) else 0
```

### `PhyslibColdAtoms.Scattering.norm_hop_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_hop_le (φ : ℝ) (m n : ℤ) :
  ‖PhyslibColdAtoms.Scattering.hop φ m n‖ ≤ 1
```

### `PhyslibColdAtoms.Scattering.hop_eq_zero`

```lean
theorem PhyslibColdAtoms.Scattering.hop_eq_zero {φ : ℝ} {m n : ℤ} (h : m ≠ n + 1) (h' : n ≠ m + 1) :
  PhyslibColdAtoms.Scattering.hop φ m n = 0
```

Hypotheses:

- `h : m ≠ n + 1`
- `h' : n ≠ m + 1`

### `PhyslibColdAtoms.Scattering.conj_hop`

```lean
theorem PhyslibColdAtoms.Scattering.conj_hop (φ : ℝ) (m n : ℤ) :
  (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.hop φ m n) = PhyslibColdAtoms.Scattering.hop φ n m
```

### `PhyslibColdAtoms.Scattering.rungs`

The rungs of all states: `0` and `1` for the two states of the pulse.

```lean
def PhyslibColdAtoms.Scattering.rungs.{u_2} {ρ : Type u_2} (rung : ρ → ℤ) : Fin 2 ⊕ ρ → ℤ
```

Definition:

```lean
def rungs (rung : ρ → ℤ) : Fin 2 ⊕ ρ → ℤ := Sum.elim ![0, 1] rung
```

### `PhyslibColdAtoms.Scattering.ladder`

**A laser beam on a ladder of momentum states.** Each step up or down the ladder has the same strength. `energy` are the energies over `ħ` in the frame that turns with the lasers.

```lean
def PhyslibColdAtoms.Scattering.ladder.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  (energy : Fin 2 ⊕ ρ → S → ℝ) (rung : ρ → ℤ) (P : PhyslibQuantumMechanics.Bragg.PulseShape)
  (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) : PhyslibColdAtoms.Scattering.Lasers (Fin 2 ⊕ ρ) S
```

Definition:

```lean
noncomputable def ladder (energy : Fin 2 ⊕ ρ → S → ℝ) (rung : ρ → ℤ) (P : PulseShape) (s₀ : ℝ) (g : S → ℝ) (φ : ℝ) : Lasers (Fin 2 ⊕ ρ) S where
  energy := energy
  strength i j s := hop φ (rungs rung i) (rungs rung j) * ((if s ∈ Ico s₀ (s₀ + P.duration) then P.strength (s - s₀) / 2 else 0 : ℝ) : ℂ)
  profile _ _ v := g v
```

### `PhyslibColdAtoms.Scattering.ladder_two`

Its two states by themselves are those of `beam`.

```lean
theorem PhyslibColdAtoms.Scattering.ladder_two.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ} {P : PhyslibQuantumMechanics.Bragg.PulseShape}
  {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} :
  (PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).two =
    PhyslibColdAtoms.Scattering.beam (fun a => energy (Sum.inl a)) P s₀ g φ
```

### `PhyslibColdAtoms.Scattering.ladder_regular`

```lean
theorem PhyslibColdAtoms.Scattering.ladder_regular.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  {ρ : Type u_2} {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ}
  {P : PhyslibQuantumMechanics.Bragg.PulseShape} {s₀ : ℝ} {g : S → ℝ} {φ : ℝ}
  (cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (energy i)) (cg : Continuous g) (g0 : ∀ (v : S), 0 ≤ g v)
  {B : ℝ} (hB : ∀ (v : S), g v ≤ B) :
  ∃ A, 0 ≤ A ∧ (PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).Regular A B
```

Hypotheses:

- `cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (energy i)`
- `cg : Continuous g`
- `g0 : ∀ (v : S), 0 ≤ g v`
- `hB : ∀ (v : S), g v ≤ B`

### `PhyslibColdAtoms.Scattering.ladder_hermitian`

```lean
theorem PhyslibColdAtoms.Scattering.ladder_hermitian.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ} {P : PhyslibQuantumMechanics.Bragg.PulseShape}
  {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} : (PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).Hermitian
```

### `PhyslibColdAtoms.Scattering.switched_ladder`

```lean
theorem PhyslibColdAtoms.Scattering.switched_ladder.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ} {P : PhyslibQuantumMechanics.Bragg.PulseShape}
  {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} :
  PhyslibColdAtoms.Scattering.Lasers.Switched fun s i j =>
    (PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).strength i j s
```

### `PhyslibColdAtoms.Scattering.Lasers.Switched.right`

Just after a switch the strength is the new one.

```lean
theorem PhyslibColdAtoms.Scattering.Lasers.Switched.right.{u_3} {V : Type u_3} [TopologicalSpace V]
  {f : ℝ → V} (h : PhyslibColdAtoms.Scattering.Lasers.Switched f) (s : ℝ) :
  ContinuousWithinAt f (Set.Ici s) s
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.Lasers.Switched f`

### `PhyslibColdAtoms.Scattering.measurable_ladder`

```lean
theorem PhyslibColdAtoms.Scattering.measurable_ladder.{u_1, u_2} {S : Type u_1} {ρ : Type u_2}
  {energy : Fin 2 ⊕ ρ → S → ℝ} {rung : ρ → ℤ} {P : PhyslibQuantumMechanics.Bragg.PulseShape}
  {s₀ : ℝ} {g : S → ℝ} {φ : ℝ} (i j : Fin 2 ⊕ ρ) :
  Measurable ((PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).strength i j)
```

### `PhyslibColdAtoms.Scattering.ladder_turns`

**The quiet ladder at a known place**: the pulse of the two states, and what it sends to the others.

```lean
theorem PhyslibColdAtoms.Scattering.ladder_turns.{u_1, u_2} {S : Type u_1} [NormedAddCommGroup S]
  [MeasurableSpace S] [BorelSpace S] {ρ : Type u_2} [Fintype ρ] {energy : Fin 2 ⊕ ρ → S → ℝ}
  {rung : ρ → ℤ} {P : PhyslibQuantumMechanics.Bragg.PulseShape} {s₀ : ℝ} {g : S → ℝ} {φ : ℝ}
  {u : S → S} [DecidableEq ρ] (cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (energy i)) (cg : Continuous g)
  (g0 : ∀ (v : S), 0 ≤ g v) {B : ℝ} (hB : ∀ (v : S), g v ≤ B) (cu : Continuous u) {σ₀ σ₁ : ℝ}
  (h01 : σ₀ ≤ σ₁) :
  (PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).quiet.Turns u σ₀ σ₁
    ((PhyslibColdAtoms.Scattering.ladder energy rung P s₀ g φ).spread u σ₀ σ₁
      (PhyslibColdAtoms.Scattering.beamMatrix (fun a => energy (Sum.inl a)) P s₀ g0 φ u))
```

Hypotheses:

- `[BorelSpace S]`
- `cE : ∀ (i : Fin 2 ⊕ ρ), Continuous (energy i)`
- `cg : Continuous g`
- `g0 : ∀ (v : S), 0 ≤ g v`
- `hB : ∀ (v : S), g v ≤ B`
- `cu : Continuous u`
- `h01 : σ₀ ≤ σ₁`
