# Two colliding atoms and Bragg pulses of any shape

Module `PhyslibColdAtoms.Scattering.PulsedCollision`, source [`PhyslibColdAtoms/Scattering/PulsedCollision.lean`](../../../PhyslibColdAtoms/Scattering/PulsedCollision.lean).

## Overview

After the collision the two atoms fly apart. A mirror pulse swaps the momenta `p` and `p'` of the first atom, and `-p` and `-p'` of
the second. After the same time of flight a splitting pulse mixes them. The lasers are on resonance for the mean total momentum
`P₀` and the centres of the selections. Every other pair is detuned by its Doppler shift.

## Key results

* `doppler_eq_energy₁`, `doppler_eq_energy₂` : the detunings from the kinetic energies.
* `doppler₁_eq`, `doppler₂_eq` : **the motion of the centre of mass gives the two atoms opposite detunings of the same size**, for any masses.
* `flightTurn_eq` : **two late splitting pulses turn the phase by the difference of their delays times the shift of the centre of mass.**
* `turn_ge`, `pulses_point_delay` : what this costs one pair.
* `BraggLasers` : the shapes of the four pulses, with any areas. `BraggLasers.square` and `BraggLasers.gaussian` are examples, and
  `BraggLasers.scale` has wrong strengths.
* `BraggLasers.cost` : **what the pulses cost in `S`**, from their areas and the size of the Doppler shift.
* `BraggLasers.cost_le_durations` : **only the errors of the areas and the mean square durations of the pulses count**, for every shape.
* `pulsedCHSH` : `S` for the whole sequence of real pulses.
* `LongTail.pulsed_chsh_ge` : the bound at each time after the collision.
* `LongTail.pulsed_pair_chsh` : **the bound long after the collision**, for any correlation of total and relative momentum.

## Hypotheses

Pulses of any shape and area, two splitting pulses of the same duration, and mirror pulses that are the same forwards and backwards
in time. One pair in each trial, and the same time of flight before and after the mirror pulse. A laser couples each momentum of
an atom to one other momentum. The pair is found only in the two selected pairs of momenta.

## A. The Doppler shifts

### `PhyslibColdAtoms.Scattering.TwoMasses`

Two atoms with their masses, and the value of `ħ`.

```lean
structure PhyslibColdAtoms.Scattering.TwoMasses : Type
```

Definition:

```lean
structure TwoMasses where
  ħ : ℝ
  m₁ : ℝ
  m₂ : ℝ
  ħ_pos : 0 < ħ
  m₁_pos : 0 < m₁
  m₂_pos : 0 < m₂
```

### `PhyslibColdAtoms.Scattering.TwoMasses.total`

The total mass.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.total (M : PhyslibColdAtoms.Scattering.TwoMasses) : ℝ
```

Definition:

```lean
noncomputable def total : ℝ := M.m₁ + M.m₂
```

### `PhyslibColdAtoms.Scattering.TwoMasses.μ₁`

The first atom's fraction of the mass.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.μ₁ (M : PhyslibColdAtoms.Scattering.TwoMasses) : ℝ
```

Definition:

```lean
noncomputable def μ₁ : ℝ := M.m₁ / M.total
```

### `PhyslibColdAtoms.Scattering.TwoMasses.μ₂`

The second atom's fraction of the mass.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.μ₂ (M : PhyslibColdAtoms.Scattering.TwoMasses) : ℝ
```

Definition:

```lean
noncomputable def μ₂ : ℝ := M.m₂ / M.total
```

### `PhyslibColdAtoms.Scattering.TwoMasses.c`

`ħ/2m_r` with the reduced mass `m_r = m₁m₂/(m₁ + m₂)`. The relative wave obeys `i∂ψ/∂t = -c∇²ψ` with this `c`.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.c (M : PhyslibColdAtoms.Scattering.TwoMasses) : ℝ
```

Definition:

```lean
noncomputable def c : ℝ := M.ħ * M.total / (2 * (M.m₁ * M.m₂))
```

### `PhyslibColdAtoms.Scattering.TwoMasses.total_pos`

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.total_pos (M : PhyslibColdAtoms.Scattering.TwoMasses) :
  0 < M.total
```

### `PhyslibColdAtoms.Scattering.TwoMasses.c_pos`

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.c_pos (M : PhyslibColdAtoms.Scattering.TwoMasses) : 0 < M.c
```

### `PhyslibColdAtoms.Scattering.TwoMasses.μ_add`

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.μ_add (M : PhyslibColdAtoms.Scattering.TwoMasses) :
  M.μ₁ + M.μ₂ = 1
```

### `PhyslibColdAtoms.Scattering.TwoMasses.doppler₁`

The detuning of the first atom, `-ħq·y/m₁` for the offset `y = μ₁(P - P₀) + x` of its momentum. The laser takes it from `p + y`
to `p + q + y`.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.doppler₁ (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ q P x : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def doppler₁ (P₀ q P x : Space3) : ℝ := -(M.ħ / M.m₁ * inner ℝ q (M.μ₁ • (P - P₀) + x))
```

### `PhyslibColdAtoms.Scattering.TwoMasses.doppler₂`

The detuning of the second atom, which gets the opposite momentum, with the offset `μ₂(P - P₀) - x`.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.doppler₂ (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ q P x : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def doppler₂ (P₀ q P x : Space3) : ℝ := M.ħ / M.m₂ * inner ℝ q (M.μ₂ • (P - P₀) - x)
```

### `PhyslibColdAtoms.Scattering.TwoMasses.centreShift`

The Doppler shift `ħq·(P - P₀)/(m₁ + m₂)` from the motion of the centre of mass.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.centreShift (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ q P : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def centreShift (P₀ q P : Space3) : ℝ := M.ħ / M.total * inner ℝ q (P - P₀)
```

### `PhyslibColdAtoms.Scattering.TwoMasses.doppler_eq_energy₁`

The first atom's detuning from its kinetic energies: the step of `ħk²/2m₁` from `k₁` to `k₁ + q` for the atom at hand, against
the one for the centre.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.doppler_eq_energy₁ (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ p p' P x : PhyslibColdAtoms.Scattering.Space3) :
  M.ħ / (2 * M.m₁) * ‖M.μ₁ • P + (p' + x)‖ ^ 2 - M.ħ / (2 * M.m₁) * ‖M.μ₁ • P + (p + x)‖ ^ 2 -
      (M.ħ / (2 * M.m₁) * ‖M.μ₁ • P₀ + p'‖ ^ 2 - M.ħ / (2 * M.m₁) * ‖M.μ₁ • P₀ + p‖ ^ 2) =
    -M.doppler₁ P₀ (p' - p) P x
```

### `PhyslibColdAtoms.Scattering.TwoMasses.doppler_eq_energy₂`

The same for the second atom, which goes from `-p` to `-p'`.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.doppler_eq_energy₂ (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ p p' P x : PhyslibColdAtoms.Scattering.Space3) :
  M.ħ / (2 * M.m₂) * ‖M.μ₂ • P - (p' + x)‖ ^ 2 - M.ħ / (2 * M.m₂) * ‖M.μ₂ • P - (p + x)‖ ^ 2 -
      (M.ħ / (2 * M.m₂) * ‖M.μ₂ • P₀ - p'‖ ^ 2 - M.ħ / (2 * M.m₂) * ‖M.μ₂ • P₀ - p‖ ^ 2) =
    -M.doppler₂ P₀ (p' - p) P x
```

### `PhyslibColdAtoms.Scattering.TwoMasses.doppler₁_eq`

**The motion of the centre of mass detunes the first atom by `-ħq·(P - P₀)/(m₁ + m₂)`**, whatever its mass ...

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.doppler₁_eq (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ q P x : PhyslibColdAtoms.Scattering.Space3) :
  M.doppler₁ P₀ q P x = -M.centreShift P₀ q P - M.ħ / M.m₁ * inner ℝ q x
```

### `PhyslibColdAtoms.Scattering.TwoMasses.doppler₂_eq`

**... and the second by the opposite of that.**

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.doppler₂_eq (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (P₀ q P x : PhyslibColdAtoms.Scattering.Space3) :
  M.doppler₂ P₀ q P x = M.centreShift P₀ q P - M.ħ / M.m₂ * inner ℝ q x
```

### `PhyslibColdAtoms.Scattering.TwoMasses.energyPhase_mul`

The phases of the two atoms in free flight are those of the total and of the relative momentum.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.energyPhase_mul (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (t : ℝ) (P K : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + K‖ *
      PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - K‖ =
    PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.total)) t ‖P‖ *
      PhyslibColdAtoms.Scattering.energyPhase M.c t ‖K‖
```

### `PhyslibColdAtoms.Scattering.TwoMasses.flightPhase`

The phase between the two paths that all pairs get when the splitting pulses come `T₁` and `T₂` too late.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.flightPhase (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (T₁ T₂ : ℝ) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def flightPhase (T₁ T₂ : ℝ) (P₀ p p' : Space3) : ℝ :=
  T₁ * (M.ħ / (2 * M.m₁) * ‖M.μ₁ • P₀ + p'‖ ^ 2 - M.ħ / (2 * M.m₁) * ‖M.μ₁ • P₀ + p‖ ^ 2) +
    T₂ * (M.ħ / (2 * M.m₂) * ‖M.μ₂ • P₀ - p'‖ ^ 2 - M.ħ / (2 * M.m₂) * ‖M.μ₂ • P₀ - p‖ ^ 2)
```

### `PhyslibColdAtoms.Scattering.TwoMasses.flightTurn`

The rest of this phase, which depends on the pair through its two Doppler shifts.

```lean
def PhyslibColdAtoms.Scattering.TwoMasses.flightTurn (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (T₁ T₂ : ℝ) (P₀ q P x : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def flightTurn (T₁ T₂ : ℝ) (P₀ q P x : Space3) : ℝ := -(T₁ * M.doppler₁ P₀ q P x + T₂ * M.doppler₂ P₀ q P x)
```

### `PhyslibColdAtoms.Scattering.TwoMasses.flightTurn_eq`

**Only the difference of the two delays meets the motion of the centre of mass.** A common delay leaves the offset `x` alone.

```lean
theorem PhyslibColdAtoms.Scattering.TwoMasses.flightTurn_eq (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (T₁ T₂ : ℝ) (P₀ q P x : PhyslibColdAtoms.Scattering.Space3) :
  M.flightTurn T₁ T₂ P₀ q P x =
    (T₁ - T₂) * M.centreShift P₀ q P + (T₁ * (M.ħ / M.m₁) + T₂ * (M.ħ / M.m₂)) * inner ℝ q x
```

### `PhyslibColdAtoms.Scattering.energyPhase_add`

A flight that takes `T` longer.

```lean
theorem PhyslibColdAtoms.Scattering.energyPhase_add (c t T k : ℝ) :
  PhyslibColdAtoms.Scattering.energyPhase c (t + T) k =
    PhyslibColdAtoms.Scattering.energyPhase c t k *
      PhyslibQuantumMechanics.Bragg.ph (-(T * (c * k ^ 2)))
```

### `PhyslibColdAtoms.Scattering.conj_ph`

```lean
theorem PhyslibColdAtoms.Scattering.conj_ph (θ : ℝ) :
  (starRingEnd ℂ) (PhyslibQuantumMechanics.Bragg.ph θ) = PhyslibQuantumMechanics.Bragg.ph (-θ)
```

### `PhyslibColdAtoms.Scattering.energyPhase_delay`

**The phase from two delays of the splitting pulses.**

```lean
theorem PhyslibColdAtoms.Scattering.energyPhase_delay (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (t T₁ T₂ : ℝ) (P₀ p p' P x : PhyslibColdAtoms.Scattering.Space3) :
  (starRingEnd ℂ)
          (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) (t + T₁)
            ‖M.μ₁ • P + (p' + x)‖) *
        PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) (t + T₁) ‖M.μ₁ • P + (p + x)‖ *
      ((starRingEnd ℂ)
          (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) (t + T₂)
            ‖M.μ₂ • P - (p' + x)‖) *
        PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) (t + T₂) ‖M.μ₂ • P - (p + x)‖) =
    PhyslibQuantumMechanics.Bragg.ph
        (M.flightPhase T₁ T₂ P₀ p p' + M.flightTurn T₁ T₂ P₀ (p' - p) P x) *
      ((starRingEnd ℂ)
            (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + (p' + x)‖) *
          PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + (p + x)‖ *
        ((starRingEnd ℂ)
            (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - (p' + x)‖) *
          PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - (p + x)‖))
```

### `PhyslibColdAtoms.Scattering.turn_ge`

**What a turn of the phase costs**: the second order of the angle, for a small part `σ` of the contrast that is missing already.

```lean
theorem PhyslibColdAtoms.Scattering.turn_ge {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) {z : ℂ} {N : ℝ}
  (hz : 2 * ‖z‖ ≤ N) :
  (1 + σ) * (2 * z.re) - σ * N - (1 + 1 / σ) * (θ ^ 2 / 2) * N ≤
    2 * (PhyslibQuantumMechanics.Bragg.ph θ * z).re
```

Hypotheses:

- `hσ : 0 < σ`
- `hz : 2 * ‖z‖ ≤ N`

## B. The sequence of pulses

### `PhyslibColdAtoms.Scattering.BraggLasers`

**The four pulses**, with their shapes, and the laser phases of the two mirror pulses. The areas may have any value, and the two splitting pulses
may differ. A mirror pulse is the same forwards and backwards in time.

```lean
structure PhyslibColdAtoms.Scattering.BraggLasers : Type
```

Definition:

```lean
structure BraggLasers where
  split₁ : PulseShape
  split₂ : PulseShape
  mirror₁ : PulseShape
  mirror₂ : PulseShape
  phase₁ : ℝ
  phase₂ : ℝ
  split_duration : split₁.duration = split₂.duration
  mirror₁_symm : mirror₁.IsSymmetric
  mirror₂_symm : mirror₂.IsSymmetric
```

### `PhyslibColdAtoms.Scattering.BraggLasers.square`

Four square pulses with the Rabi frequencies `Ω` (both splitting pulses), `Ω₁` and `Ω₂`, and the exact areas `π/2` and `π`.

```lean
def PhyslibColdAtoms.Scattering.BraggLasers.square {Ω Ω₁ Ω₂ : ℝ} (h : 0 < Ω) (h₁ : 0 < Ω₁) (h₂ : 0 < Ω₂)
  (χ₁ χ₂ : ℝ) : PhyslibColdAtoms.Scattering.BraggLasers
```

Definition:

```lean
noncomputable def square {Ω Ω₁ Ω₂ : ℝ} (h : 0 < Ω) (h₁ : 0 < Ω₁) (h₂ : 0 < Ω₂) (χ₁ χ₂ : ℝ) : BraggLasers where
  split₁ := PulseShape.square h.le (T := Real.pi / (2 * Ω)) (by positivity)
  split₂ := PulseShape.square h.le (T := Real.pi / (2 * Ω)) (by positivity)
  mirror₁ := PulseShape.square h₁.le (T := Real.pi / Ω₁) (by positivity)
  mirror₂ := PulseShape.square h₂.le (T := Real.pi / Ω₂) (by positivity)
  phase₁ := χ₁
  phase₂ := χ₂
  split_duration := rfl
  mirror₁_symm := fun _ _ => rfl
  mirror₂_symm := fun _ _ => rfl
```

### `PhyslibColdAtoms.Scattering.BraggLasers.gaussian`

**Four Gaussian pulses** of the widths `w` (both splitting pulses), `w₁` and `w₂`, each cut off after the time `T`, `T₁` or `T₂`, with the
exact areas `π/2` and `π`.

```lean
def PhyslibColdAtoms.Scattering.BraggLasers.gaussian (w w₁ w₂ : ℝ) {T T₁ T₂ : ℝ} (h : 0 < T)
  (h₁ : 0 < T₁) (h₂ : 0 < T₂) (χ₁ χ₂ : ℝ) : PhyslibColdAtoms.Scattering.BraggLasers
```

Definition:

```lean
noncomputable def gaussian (w w₁ w₂ : ℝ) {T T₁ T₂ : ℝ} (h : 0 < T) (h₁ : 0 < T₁) (h₂ : 0 < T₂) (χ₁ χ₂ : ℝ) : BraggLasers where
  split₁ := PulseShape.gaussian w (A := Real.pi / 2) (by positivity) h
  split₂ := PulseShape.gaussian w (A := Real.pi / 2) (by positivity) h
  mirror₁ := PulseShape.gaussian w₁ Real.pi_pos.le h₁
  mirror₂ := PulseShape.gaussian w₂ Real.pi_pos.le h₂
  phase₁ := χ₁
  phase₂ := χ₂
  split_duration := rfl
  mirror₁_symm := PulseShape.isSymmetric_gaussian _ _ _
  mirror₂_symm := PulseShape.isSymmetric_gaussian _ _ _
```

### `PhyslibColdAtoms.Scattering.BraggLasers.gaussian_durations`

The mean square durations of Gaussian pulses are at most the squares of their widths.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.gaussian_durations {w w₁ w₂ : ℝ} (hw : 0 < w) (hw₁ : 0 < w₁)
  (hw₂ : 0 < w₂) {T T₁ T₂ : ℝ} (h : 0 < T) (h₁ : 0 < T₁) (h₂ : 0 < T₂) (χ₁ χ₂ : ℝ) :
  (PhyslibColdAtoms.Scattering.BraggLasers.gaussian w w₁ w₂ h h₁ h₂ χ₁ χ₂).split₁.meanSquare ≤
      w ^ 2 ∧
    (PhyslibColdAtoms.Scattering.BraggLasers.gaussian w w₁ w₂ h h₁ h₂ χ₁ χ₂).split₂.meanSquare ≤
        w ^ 2 ∧
      (PhyslibColdAtoms.Scattering.BraggLasers.gaussian w w₁ w₂ h h₁ h₂ χ₁ χ₂).mirror₁.meanSquare ≤
          w₁ ^ 2 ∧
        (PhyslibColdAtoms.Scattering.BraggLasers.gaussian w w₁ w₂ h h₁ h₂ χ₁
                χ₂).mirror₂.meanSquare ≤
          w₂ ^ 2
```

Hypotheses:

- `hw : 0 < w`
- `hw₁ : 0 < w₁`
- `hw₂ : 0 < w₂`
- `h : 0 < T`
- `h₁ : 0 < T₁`
- `h₂ : 0 < T₂`

### `PhyslibColdAtoms.Scattering.BraggLasers.scale`

**The same lasers with the wrong strengths**: each pulse has its strength multiplied by its own factor, as when the power is off or the two kinds
of atoms couple to the light differently.

```lean
def PhyslibColdAtoms.Scattering.BraggLasers.scale (B : PhyslibColdAtoms.Scattering.BraggLasers)
  {r₁ r₂ r₁' r₂' : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h₁' : 0 ≤ r₁') (h₂' : 0 ≤ r₂') :
  PhyslibColdAtoms.Scattering.BraggLasers
```

Definition:

```lean
def scale (B : BraggLasers) {r₁ r₂ r₁' r₂' : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (h₁' : 0 ≤ r₁') (h₂' : 0 ≤ r₂') : BraggLasers where
  split₁ := B.split₁.scale h₁
  split₂ := B.split₂.scale h₂
  mirror₁ := B.mirror₁.scale h₁'
  mirror₂ := B.mirror₂.scale h₂'
  phase₁ := B.phase₁
  phase₂ := B.phase₂
  split_duration := B.split_duration
  mirror₁_symm := B.mirror₁.isSymmetric_scale h₁' B.mirror₁_symm
  mirror₂_symm := B.mirror₂.isSymmetric_scale h₂' B.mirror₂_symm
```

### `PhyslibColdAtoms.Scattering.BraggLasers.cost`

**What the four pulses cost in `S`** for the size `D` of the Doppler shift: `18` times the squares of the amplitudes that the mirror pulses miss,
and `22` times the squares of the biases of the splitting pulses. A wrong area and the Doppler shift add up in each of them.

```lean
def PhyslibColdAtoms.Scattering.BraggLasers.cost (B : PhyslibColdAtoms.Scattering.BraggLasers) (D : ℝ) :
  ℝ
```

Definition:

```lean
noncomputable def cost (D : ℝ) : ℝ := 18 * (mirrorMiss B.mirror₁ D ^ 2 + mirrorMiss B.mirror₂ D ^ 2) +
  22 * (splitBias B.split₁ D ^ 2 + splitBias B.split₂ D ^ 2)
```

### `PhyslibColdAtoms.Scattering.BraggLasers.cost_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.cost_nonneg (B : PhyslibColdAtoms.Scattering.BraggLasers)
  (D : ℝ) : 0 ≤ B.cost D
```

### `PhyslibColdAtoms.Scattering.BraggLasers.mismatch`

How much the two splitting pulses differ.

```lean
def PhyslibColdAtoms.Scattering.BraggLasers.mismatch (B : PhyslibColdAtoms.Scattering.BraggLasers) : ℝ
```

Definition:

```lean
noncomputable def mismatch : ℝ := B.split₁.mismatch B.split₂
```

### `PhyslibColdAtoms.Scattering.BraggLasers.mismatch_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.mismatch_nonneg
  (B : PhyslibColdAtoms.Scattering.BraggLasers) : 0 ≤ B.mismatch
```

### `PhyslibColdAtoms.Scattering.BraggLasers.cost_of_exact`

**Exact areas**: only the Doppler shift costs something, the second order at the mirror pulses and the fourth at the splitting pulses.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.cost_of_exact (B : PhyslibColdAtoms.Scattering.BraggLasers)
  (h₁ : B.split₁.area = Real.pi / 2) (h₂ : B.split₂.area = Real.pi / 2)
  (h₁' : B.mirror₁.area = Real.pi) (h₂' : B.mirror₂.area = Real.pi) (D : ℝ) :
  B.cost D =
    18 * D ^ 2 * (B.mirror₁.missTime ^ 2 + B.mirror₂.missTime ^ 2) +
      22 * D ^ 4 * (B.split₁.tipArea ^ 2 + B.split₂.tipArea ^ 2)
```

Hypotheses:

- `h₁ : B.split₁.area = Real.pi / 2`
- `h₂ : B.split₂.area = Real.pi / 2`
- `h₁' : B.mirror₁.area = Real.pi`
- `h₂' : B.mirror₂.area = Real.pi`

### `PhyslibColdAtoms.Scattering.BraggLasers.cost_square`

The cost of four square pulses with the exact areas.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.cost_square {Ω Ω₁ Ω₂ : ℝ} (h : 0 < Ω) (h₁ : 0 < Ω₁)
  (h₂ : 0 < Ω₂) (χ₁ χ₂ D : ℝ) :
  (PhyslibColdAtoms.Scattering.BraggLasers.square h h₁ h₂ χ₁ χ₂).cost D =
    18 * D ^ 2 * (1 / Ω₁ ^ 2 + 1 / Ω₂ ^ 2) + 44 * (1 - Real.pi / 4) ^ 2 * (D / Ω) ^ 4
```

Hypotheses:

- `h : 0 < Ω`
- `h₁ : 0 < Ω₁`
- `h₂ : 0 < Ω₂`

### `PhyslibColdAtoms.Scattering.BraggLasers.missTime_le_duration`

A mirror pulse with an area close to `π`: the part from the detuning comes from the rms duration.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.missTime_le_duration
  {S : PhyslibQuantumMechanics.Bragg.PulseShape} (h : |S.area - Real.pi| ≤ 3 / 10) :
  S.missTime ≤ 5 / 4 * √S.meanSquare
```

Hypotheses:

- `h : |S.area - Real.pi| ≤ 3 / 10`

### `PhyslibColdAtoms.Scattering.BraggLasers.mirrorMiss_le_duration`

The missed amplitude of such a pulse, from the error of the area and the rms duration.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.mirrorMiss_le_duration
  {S : PhyslibQuantumMechanics.Bragg.PulseShape} (h : |S.area - Real.pi| ≤ 3 / 10) (D : ℝ) :
  PhyslibColdAtoms.Scattering.mirrorMiss S D ≤ |S.area - Real.pi| / 2 + 5 / 4 * |D| * √S.meanSquare
```

Hypotheses:

- `h : |S.area - Real.pi| ≤ 3 / 10`

### `PhyslibColdAtoms.Scattering.BraggLasers.tipArea_le_duration`

A splitting pulse with an area close to `π/2`: the part of the bias from the detuning comes from the mean square duration.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.tipArea_le_duration
  {S : PhyslibQuantumMechanics.Bragg.PulseShape} (h : |S.area - Real.pi / 2| ≤ 3 / 20) :
  S.tipArea ≤ 3 / 2 * S.meanSquare
```

Hypotheses:

- `h : |S.area - Real.pi / 2| ≤ 3 / 20`

### `PhyslibColdAtoms.Scattering.BraggLasers.splitBias_le_duration`

The bias of such a pulse, from the error of the area and the mean square duration.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.splitBias_le_duration
  {S : PhyslibQuantumMechanics.Bragg.PulseShape} (h : |S.area - Real.pi / 2| ≤ 3 / 20) (D : ℝ) :
  PhyslibColdAtoms.Scattering.splitBias S D ≤ |S.area - Real.pi / 2| + 3 / 2 * D ^ 2 * S.meanSquare
```

Hypotheses:

- `h : |S.area - Real.pi / 2| ≤ 3 / 20`

### `PhyslibColdAtoms.Scattering.BraggLasers.cost_le_durations`

**The cost of the pulses from the errors of their areas and their mean square durations alone**, for every shape, if each area is right within
a tenth.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.cost_le_durations
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (h₁ : |B.split₁.area - Real.pi / 2| ≤ 3 / 20)
  (h₂ : |B.split₂.area - Real.pi / 2| ≤ 3 / 20) (h₁' : |B.mirror₁.area - Real.pi| ≤ 3 / 10)
  (h₂' : |B.mirror₂.area - Real.pi| ≤ 3 / 10) (D : ℝ) :
  B.cost D ≤
    18 *
        ((|B.mirror₁.area - Real.pi| / 2 + 5 / 4 * |D| * √B.mirror₁.meanSquare) ^ 2 +
          (|B.mirror₂.area - Real.pi| / 2 + 5 / 4 * |D| * √B.mirror₂.meanSquare) ^ 2) +
      22 *
        ((|B.split₁.area - Real.pi / 2| + 3 / 2 * D ^ 2 * B.split₁.meanSquare) ^ 2 +
          (|B.split₂.area - Real.pi / 2| + 3 / 2 * D ^ 2 * B.split₂.meanSquare) ^ 2)
```

Hypotheses:

- `h₁ : |B.split₁.area - Real.pi / 2| ≤ 3 / 20`
- `h₂ : |B.split₂.area - Real.pi / 2| ≤ 3 / 20`
- `h₁' : |B.mirror₁.area - Real.pi| ≤ 3 / 10`
- `h₂' : |B.mirror₂.area - Real.pi| ≤ 3 / 10`

### `PhyslibColdAtoms.Scattering.BraggLasers.Within`

**Good enough pulses**: the mean square durations, the errors of the four areas and the mismatch of the two splitting pulses are all below `ε`.

```lean
structure PhyslibColdAtoms.Scattering.BraggLasers.Within (B : PhyslibColdAtoms.Scattering.BraggLasers)
  (ε : ℝ) : Prop
```

Definition:

```lean
structure Within (ε : ℝ) : Prop where
  split₁_short : B.split₁.meanSquare < ε
  split₂_short : B.split₂.meanSquare < ε
  mirror₁_short : B.mirror₁.meanSquare < ε
  mirror₂_short : B.mirror₂.meanSquare < ε
  split₁_area : |B.split₁.area - Real.pi / 2| < ε
  split₂_area : |B.split₂.area - Real.pi / 2| < ε
  mirror₁_area : |B.mirror₁.area - Real.pi| < ε
  mirror₂_area : |B.mirror₂.area - Real.pi| < ε
  match_split : B.mismatch < ε
```

### `PhyslibColdAtoms.Scattering.BraggLasers.within_scale`

**Lasers that are right up to wrong strengths**: pulses with the exact areas and equal splitting pulses, each with a strength that is off by at
most the part `e`.

```lean
theorem PhyslibColdAtoms.Scattering.BraggLasers.within_scale (B : PhyslibColdAtoms.Scattering.BraggLasers)
  {ε e : ℝ} (h : B.split₁ = B.split₂) (h₁ : B.split₁.area = Real.pi / 2)
  (h₁' : B.mirror₁.area = Real.pi) (h₂' : B.mirror₂.area = Real.pi) (v : B.split₁.meanSquare < ε)
  (v₁ : B.mirror₁.meanSquare < ε) (v₂ : B.mirror₂.meanSquare < ε) {r₁ r₂ r₁' r₂' : ℝ} (p₁ : 0 < r₁)
  (p₂ : 0 < r₂) (p₁' : 0 < r₁') (p₂' : 0 < r₂') (e₁ : |r₁ - 1| ≤ e) (e₂ : |r₂ - 1| ≤ e)
  (e₁' : |r₁' - 1| ≤ e) (e₂' : |r₂' - 1| ≤ e) (he : 4 * e < ε) : (B.scale ⋯ ⋯ ⋯ ⋯).Within ε
```

Hypotheses:

- `h : B.split₁ = B.split₂`
- `h₁ : B.split₁.area = Real.pi / 2`
- `h₁' : B.mirror₁.area = Real.pi`
- `h₂' : B.mirror₂.area = Real.pi`
- `v : B.split₁.meanSquare < ε`
- `v₁ : B.mirror₁.meanSquare < ε`
- `v₂ : B.mirror₂.meanSquare < ε`
- `p₁ : 0 < r₁`
- `p₂ : 0 < r₂`
- `p₁' : 0 < r₁'`
- `p₂' : 0 < r₂'`
- `e₁ : |r₁ - 1| ≤ e`
- `e₂ : |r₂ - 1| ≤ e`
- `e₁' : |r₁' - 1| ≤ e`
- `e₂' : |r₂' - 1| ≤ e`
- `he : 4 * e < ε`

### `PhyslibColdAtoms.Scattering.atomPulses`

What one atom goes through: a mirror pulse `S'`, the flight with the phases `d₀`, `d₁`, and a splitting pulse `S` with the phase `φ`.

```lean
def PhyslibColdAtoms.Scattering.atomPulses (S S' : PhyslibQuantumMechanics.Bragg.PulseShape) (χ Δ : ℝ)
  (d₀ d₁ : ℂ) (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def atomPulses (S S' : PulseShape) (χ Δ : ℝ) (d₀ d₁ : ℂ) (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  wholePulse S Δ φ * (!![d₀, 0; 0, d₁] * wholePulse S' Δ χ)
```

### `PhyslibColdAtoms.Scattering.pulses₁`

The pulses of the first atom, for the total momentum `P` and the offset `x`.

```lean
def PhyslibColdAtoms.Scattering.pulses₁ (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t φ : ℝ) (P x : PhyslibColdAtoms.Scattering.Space3) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def pulses₁ (P₀ p p' : Space3) (t φ : ℝ) (P x : Space3) : Matrix (Fin 2) (Fin 2) ℂ :=
  atomPulses B.split₁ B.mirror₁ B.phase₁ (M.doppler₁ P₀ (p' - p) P x) (energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + (p + x)‖)
    (energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + (p' + x)‖) φ
```

### `PhyslibColdAtoms.Scattering.pulses₂`

The pulses of the second atom.

```lean
def PhyslibColdAtoms.Scattering.pulses₂ (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t φ : ℝ) (P x : PhyslibColdAtoms.Scattering.Space3) : Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def pulses₂ (P₀ p p' : Space3) (t φ : ℝ) (P x : Space3) : Matrix (Fin 2) (Fin 2) ℂ :=
  atomPulses B.split₂ B.mirror₂ B.phase₂ (M.doppler₂ P₀ (p' - p) P x) (energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - (p + x)‖)
    (energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - (p' + x)‖) φ
```

### `PhyslibColdAtoms.Scattering.pulsedCHSH`

**The CHSH value with real pulses.** The pairs have the relative wave `Ψ P` when the mirror pulse comes, a time `t` after the
collision, and the splitting pulse comes after the same time again. The selections are `p + V` and `p' + V`.

```lean
def PhyslibColdAtoms.Scattering.pulsedCHSH (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers)
  (ρ : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) (t : ℝ)
  (Ψ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ)
  (p p' : PhyslibColdAtoms.Scattering.Space3) (V : Set PhyslibColdAtoms.Scattering.Space3)
  (a₀ a₁ b₀ b₁ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pulsedCHSH (ρ : Measure Space3) (P₀ : Space3) (t : ℝ) (Ψ : Space3 → Space3 → ℂ) (p p' : Space3) (V : Set Space3)
    (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  bellS (fun φ₁ φ₂ => labelPulseCorr ρ (volume.restrict V) (pulses₁ M B P₀ p p' t φ₁) (pulses₂ M B P₀ p p' t φ₂)
    (fun P x => momenta (Ψ P) (p + x)) fun P x => momenta (Ψ P) (p' + x)) a₀ a₁ b₀ b₁
```

### `PhyslibColdAtoms.Scattering.pairPrice`

What the pulses cost for one total momentum `P` and one offset `x`.

```lean
def PhyslibColdAtoms.Scattering.pairPrice (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (κ : ℝ)
  (P₀ q P x : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def pairPrice (κ : ℝ) (P₀ q P x : Space3) : ℝ :=
  pulsePrice κ (|M.doppler₁ P₀ q P x + M.doppler₂ P₀ q P x| * B.split₁.duration + B.mismatch) (splitBias B.split₁ (M.doppler₁ P₀ q P x))
    (splitBias B.split₂ (M.doppler₂ P₀ q P x)) (mirrorMiss B.mirror₁ (M.doppler₁ P₀ q P x)) (mirrorMiss B.mirror₂ (M.doppler₂ P₀ q P x))
```

### `PhyslibColdAtoms.Scattering.continuous_doppler`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_doppler.{u_1} (M : PhyslibColdAtoms.Scattering.TwoMasses)
  {α : Type u_1} [TopologicalSpace α] {f g : α → PhyslibColdAtoms.Scattering.Space3}
  (hf : Continuous f) (hg : Continuous g) (P₀ q : PhyslibColdAtoms.Scattering.Space3) :
  (Continuous fun a => M.doppler₁ P₀ q (f a) (g a)) ∧
    Continuous fun a => M.doppler₂ P₀ q (f a) (g a)
```

Hypotheses:

- `hf : Continuous f`
- `hg : Continuous g`

### `PhyslibColdAtoms.Scattering.flight_mirror_mem`

```lean
theorem PhyslibColdAtoms.Scattering.flight_mirror_mem (S' : PhyslibQuantumMechanics.Bragg.PulseShape)
  (χ Δ : ℝ) {d₀ d₁ : ℂ} (h₀ : ‖d₀‖ = 1) (h₁ : ‖d₁‖ = 1) :
  !![d₀, 0; 0, d₁] * PhyslibColdAtoms.Scattering.wholePulse S' Δ χ ∈ Matrix.unitaryGroup (Fin 2) ℂ
```

Hypotheses:

- `h₀ : ‖d₀‖ = 1`
- `h₁ : ‖d₁‖ = 1`

### `PhyslibColdAtoms.Scattering.atomPulses_mem`

```lean
theorem PhyslibColdAtoms.Scattering.atomPulses_mem (S S' : PhyslibQuantumMechanics.Bragg.PulseShape)
  (χ Δ : ℝ) {d₀ d₁ : ℂ} (h₀ : ‖d₀‖ = 1) (h₁ : ‖d₁‖ = 1) (φ : ℝ) :
  PhyslibColdAtoms.Scattering.atomPulses S S' χ Δ d₀ d₁ φ ∈ Matrix.unitaryGroup (Fin 2) ℂ
```

Hypotheses:

- `h₀ : ‖d₀‖ = 1`
- `h₁ : ‖d₁‖ = 1`

### `PhyslibColdAtoms.Scattering.continuous_atomPulses`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_atomPulses.{u_1} {α : Type u_1} [TopologicalSpace α]
  {Δ : α → ℝ} (hΔ : Continuous Δ) {d₀ d₁ : α → ℂ} (h₀ : Continuous d₀) (h₁ : Continuous d₁)
  (S S' : PhyslibQuantumMechanics.Bragg.PulseShape) (χ φ : ℝ) (i j : Fin 2) :
  Continuous fun a => PhyslibColdAtoms.Scattering.atomPulses S S' χ (Δ a) (d₀ a) (d₁ a) φ i j
```

Hypotheses:

- `hΔ : Continuous Δ`
- `h₀ : Continuous d₀`
- `h₁ : Continuous d₁`

### `PhyslibColdAtoms.Scattering.pulses_mem`

```lean
theorem PhyslibColdAtoms.Scattering.pulses_mem (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t φ : ℝ) (P x : PhyslibColdAtoms.Scattering.Space3) :
  PhyslibColdAtoms.Scattering.pulses₁ M B P₀ p p' t φ P x ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    PhyslibColdAtoms.Scattering.pulses₂ M B P₀ p p' t φ P x ∈ Matrix.unitaryGroup (Fin 2) ℂ
```

### `PhyslibColdAtoms.Scattering.continuous_pulses`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_pulses.{u_1} (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t φ : ℝ) {α : Type u_1} [TopologicalSpace α] {f g : α → PhyslibColdAtoms.Scattering.Space3}
  (hf : Continuous f) (hg : Continuous g) (i j : Fin 2) :
  (Continuous fun a => PhyslibColdAtoms.Scattering.pulses₁ M B P₀ p p' t φ (f a) (g a) i j) ∧
    Continuous fun a => PhyslibColdAtoms.Scattering.pulses₂ M B P₀ p p' t φ (f a) (g a) i j
```

Hypotheses:

- `hf : Continuous f`
- `hg : Continuous g`

### `PhyslibColdAtoms.Scattering.pair_phase`

The phase of a pair on the way through both mirrors.

```lean
theorem PhyslibColdAtoms.Scattering.pair_phase (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (p p' : PhyslibColdAtoms.Scattering.Space3) (t : ℝ)
  (P x : PhyslibColdAtoms.Scattering.Space3) (u w : ℂ) :
  (starRingEnd ℂ)
              (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + (p' + x)‖) *
            PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) t ‖M.μ₁ • P + (p + x)‖ *
          PhyslibQuantumMechanics.Bragg.ph (-(2 * B.phase₁)) *
        ((starRingEnd ℂ)
              (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - (p' + x)‖) *
            PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) t ‖M.μ₂ • P - (p + x)‖ *
          PhyslibQuantumMechanics.Bragg.ph (-(2 * B.phase₂))) *
      ((starRingEnd ℂ) u * w) =
    PhyslibQuantumMechanics.Bragg.ph (-(2 * (B.phase₁ + B.phase₂))) *
      ((starRingEnd ℂ)
          ((starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase M.c t ‖p + x‖) * u) *
        ((starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase M.c t ‖p' + x‖) * w))
```

### `PhyslibColdAtoms.Scattering.pair_phase_delay`

The same with two delays.

```lean
theorem PhyslibColdAtoms.Scattering.pair_phase_delay (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t T₁ T₂ : ℝ) (P x : PhyslibColdAtoms.Scattering.Space3) (u w : ℂ) :
  (starRingEnd ℂ)
              (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) (t + T₁)
                ‖M.μ₁ • P + (p' + x)‖) *
            PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) (t + T₁)
              ‖M.μ₁ • P + (p + x)‖ *
          PhyslibQuantumMechanics.Bragg.ph (-(2 * B.phase₁)) *
        ((starRingEnd ℂ)
              (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) (t + T₂)
                ‖M.μ₂ • P - (p' + x)‖) *
            PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) (t + T₂)
              ‖M.μ₂ • P - (p + x)‖ *
          PhyslibQuantumMechanics.Bragg.ph (-(2 * B.phase₂))) *
      ((starRingEnd ℂ) u * w) =
    PhyslibQuantumMechanics.Bragg.ph
        (M.flightPhase T₁ T₂ P₀ p p' + M.flightTurn T₁ T₂ P₀ (p' - p) P x) *
      (PhyslibQuantumMechanics.Bragg.ph (-(2 * (B.phase₁ + B.phase₂))) *
        ((starRingEnd ℂ)
            ((starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase M.c t ‖p + x‖) * u) *
          ((starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase M.c t ‖p' + x‖) * w)))
```

### `PhyslibColdAtoms.Scattering.pulses_point_times`

One pair, with the phases of two free flights of any length.

```lean
theorem PhyslibColdAtoms.Scattering.pulses_point_times (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t₁ t₂ : ℝ) {κ : ℝ} (hκ : 0 < κ) (P x : PhyslibColdAtoms.Scattering.Space3) (u w : ℂ) (α : ℝ) :
  2 * √2 *
        ((1 + κ) *
            (2 *
              (PhyslibQuantumMechanics.Bragg.ph α *
                  ((starRingEnd ℂ)
                            (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) t₁
                              ‖M.μ₁ • P + (p' + x)‖) *
                          PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₁)) t₁
                            ‖M.μ₁ • P + (p + x)‖ *
                        PhyslibQuantumMechanics.Bragg.ph (-(2 * B.phase₁)) *
                      ((starRingEnd ℂ)
                            (PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) t₂
                              ‖M.μ₂ • P - (p' + x)‖) *
                          PhyslibColdAtoms.Scattering.energyPhase (M.ħ / (2 * M.m₂)) t₂
                            ‖M.μ₂ • P - (p + x)‖ *
                        PhyslibQuantumMechanics.Bragg.ph (-(2 * B.phase₂))) *
                    ((starRingEnd ℂ) u * w))).re) -
          κ * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
      PhyslibColdAtoms.Scattering.pairPrice M B κ P₀ (p' - p) P x * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤
    PhyslibQuantumMechanics.Bell.bellS
      (fun φ₁ φ₂ =>
        PhyslibColdAtoms.Scattering.pointCorr
          (PhyslibColdAtoms.Scattering.pulses₁ M B P₀ p p' t₁ φ₁ P x)
          (PhyslibColdAtoms.Scattering.pulses₂ M B P₀ p p' t₂ φ₂ P x) u w)
      α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibColdAtoms.Scattering.pulses_point_delay`

**One pair and two delays**: the CHSH sum with real pulses when the splitting pulses come `T₁` and `T₂` too late.

```lean
theorem PhyslibColdAtoms.Scattering.pulses_point_delay (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t T₁ T₂ : ℝ) {κ : ℝ} (hκ : 0 < κ) (P x : PhyslibColdAtoms.Scattering.Space3) (u w : ℂ) (α : ℝ) :
  2 * √2 *
        ((1 + κ) *
            (2 *
              (PhyslibQuantumMechanics.Bragg.ph α *
                  (PhyslibQuantumMechanics.Bragg.ph
                      (M.flightPhase T₁ T₂ P₀ p p' + M.flightTurn T₁ T₂ P₀ (p' - p) P x) *
                    (PhyslibQuantumMechanics.Bragg.ph (-(2 * (B.phase₁ + B.phase₂))) *
                      ((starRingEnd ℂ)
                          ((starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase M.c t ‖p + x‖) *
                            u) *
                        ((starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase M.c t ‖p' + x‖) *
                          w))))).re) -
          κ * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
      PhyslibColdAtoms.Scattering.pairPrice M B κ P₀ (p' - p) P x * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤
    PhyslibQuantumMechanics.Bell.bellS
      (fun φ₁ φ₂ =>
        PhyslibColdAtoms.Scattering.pointCorr
          (PhyslibColdAtoms.Scattering.pulses₁ M B P₀ p p' (t + T₁) φ₁ P x)
          (PhyslibColdAtoms.Scattering.pulses₂ M B P₀ p p' (t + T₂) φ₂ P x) u w)
      α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `hκ : 0 < κ`

### `PhyslibColdAtoms.Scattering.pulses_point_ge`

**One pair**: the CHSH sum with real pulses, in the momenta without the phase of the free flight.

```lean
theorem PhyslibColdAtoms.Scattering.pulses_point_ge (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers) (P₀ p p' : PhyslibColdAtoms.Scattering.Space3)
  (t : ℝ) {κ : ℝ} (hκ : 0 < κ) (P x : PhyslibColdAtoms.Scattering.Space3) (u w : ℂ) (α : ℝ) :
  2 * √2 *
        ((1 + κ) *
            (2 *
              (PhyslibQuantumMechanics.Bragg.ph α *
                  (PhyslibQuantumMechanics.Bragg.ph (-(2 * (B.phase₁ + B.phase₂))) *
                    ((starRingEnd ℂ)
                        ((starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase M.c t ‖p + x‖) *
                          u) *
                      ((starRingEnd ℂ) (PhyslibColdAtoms.Scattering.energyPhase M.c t ‖p' + x‖) *
                        w)))).re) -
          κ * (‖u‖ ^ 2 + ‖w‖ ^ 2)) -
      PhyslibColdAtoms.Scattering.pairPrice M B κ P₀ (p' - p) P x * (‖u‖ ^ 2 + ‖w‖ ^ 2) ≤
    PhyslibQuantumMechanics.Bell.bellS
      (fun φ₁ φ₂ =>
        PhyslibColdAtoms.Scattering.pointCorr
          (PhyslibColdAtoms.Scattering.pulses₁ M B P₀ p p' t φ₁ P x)
          (PhyslibColdAtoms.Scattering.pulses₂ M B P₀ p p' t φ₂ P x) u w)
      α (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `hκ : 0 < κ`

## C. After the collision

### `PhyslibColdAtoms.Scattering.LongTail.tendsto_momenta_sub`

The momenta in a selection change continuously, in the mean square, with the wave.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.tendsto_momenta_sub {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) {c : ℝ} (hc : 0 < c) (t : ℝ) (V : Set PhyslibColdAtoms.Scattering.Space3)
  (r P₁ : PhyslibColdAtoms.Scattering.Space3) :
  Filter.Tendsto
    (fun P =>
      ∫ (x : PhyslibColdAtoms.Scattering.Space3) in V,
        ‖PhyslibColdAtoms.Scattering.momenta
                (↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) (F P))) (r + x) -
              PhyslibColdAtoms.Scattering.momenta
                (↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD hc t) (F P₁))) (r + x)‖ ^
          2)
    (nhds P₁) (nhds 0)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.pulsed_chsh_ge`

**The bound at the time `t` of the mirror pulse**, for any correlation of total and relative momentum. The price of the pulses
is at most `q P` for each total momentum.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.pulsed_chsh_ge {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (B : PhyslibColdAtoms.Scattering.BraggLasers)
  {ρ : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3}
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) ρ)
  (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) {V : Set PhyslibColdAtoms.Scattering.Space3}
  (hV : MeasurableSet V) {κ : ℝ} (hκ : 0 < κ) {q : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (cq : Continuous q) (q0 : ∀ (P : PhyslibColdAtoms.Scattering.Space3), 0 ≤ q P)
  (hq2 : MeasureTheory.Integrable (fun P => q P * ‖F P‖ ^ 2) ρ)
  (hq :
    ∀ (P x : PhyslibColdAtoms.Scattering.Space3),
      x ∈ V → PhyslibColdAtoms.Scattering.pairPrice M B κ P₀ (p' - p) P x ≤ q P)
  (t α : ℝ)
  (h0 :
    0 <
      ∫ (P : PhyslibColdAtoms.Scattering.Space3),
        PhyslibColdAtoms.Scattering.selWeight p p' V
          ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P)) ∂ρ) :
  2 * √2 *
        ((1 + κ) *
            (2 *
                (PhyslibQuantumMechanics.Bragg.ph α *
                    (PhyslibQuantumMechanics.Bragg.ph (-(2 * (B.phase₁ + B.phase₂))) *
                      ∫ (P : PhyslibColdAtoms.Scattering.Space3),
                        PhyslibColdAtoms.Scattering.selOverlap p p' V
                          ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P)) ∂ρ)).re /
              ∫ (P : PhyslibColdAtoms.Scattering.Space3),
                PhyslibColdAtoms.Scattering.selWeight p p' V
                  ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P)) ∂ρ) -
          κ) -
      (∫ (P : PhyslibColdAtoms.Scattering.Space3),
          q P *
            PhyslibColdAtoms.Scattering.selWeight p p' V
              ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P)) ∂ρ) /
        ∫ (P : PhyslibColdAtoms.Scattering.Space3),
          PhyslibColdAtoms.Scattering.selWeight p p' V
            ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P)) ∂ρ ≤
    PhyslibColdAtoms.Scattering.pulsedCHSH M B ρ P₀ t
      (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) p p' V α
      (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) ρ`
- `hV : MeasurableSet V`
- `hκ : 0 < κ`
- `cq : Continuous q`
- `q0 : ∀ (P : PhyslibColdAtoms.Scattering.Space3), 0 ≤ q P`
- `hq2 : MeasureTheory.Integrable (fun P => q P * ‖F P‖ ^ 2) ρ`
- `hq : ∀ (P x : PhyslibColdAtoms.Scattering.Space3), x ∈ V → PhyslibColdAtoms.Scattering.pairPrice M B κ P₀ (p' - p) P x ≤ q P`
- `h0 : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.selWeight p p' V ↑↑(PhyslibColdAtoms.Scattering.LongTail.settled hR hD ⋯ t (F P)) ∂ρ`

### `PhyslibColdAtoms.Scattering.LongTail.eventually_pulsed_chsh`

**The bound long after the collision.**

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.eventually_pulsed_chsh
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ} (hR : L.core < R)
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) (M : PhyslibColdAtoms.Scattering.TwoMasses)
  (B : PhyslibColdAtoms.Scattering.BraggLasers)
  {ρ : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3}
  {F : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.SquareIntegrable}
  (hF : Continuous F) (hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) ρ)
  (P₀ p p' : PhyslibColdAtoms.Scattering.Space3) {V : Set PhyslibColdAtoms.Scattering.Space3}
  (hV : MeasurableSet V) {κ : ℝ} (hκ : 0 < κ) {q : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (cq : Continuous q) (q0 : ∀ (P : PhyslibColdAtoms.Scattering.Space3), 0 ≤ q P)
  (hq2 : MeasureTheory.Integrable (fun P => q P * ‖F P‖ ^ 2) ρ)
  (hq :
    ∀ (P x : PhyslibColdAtoms.Scattering.Space3),
      x ∈ V → PhyslibColdAtoms.Scattering.pairPrice M B κ P₀ (p' - p) P x ≤ q P)
  (h0 :
    0 <
      ∫ (P : PhyslibColdAtoms.Scattering.Space3),
        PhyslibColdAtoms.Scattering.selWeight p p' V
          ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ)
  {S : ℝ}
  (hS :
    S <
      2 * √2 *
          ((1 + κ) *
              (2 *
                  ‖∫ (P : PhyslibColdAtoms.Scattering.Space3),
                      PhyslibColdAtoms.Scattering.selOverlap p p' V
                        ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD)
                              (F P)) ∂ρ‖ /
                ∫ (P : PhyslibColdAtoms.Scattering.Space3),
                  PhyslibColdAtoms.Scattering.selWeight p p' V
                    ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ) -
            κ) -
        (∫ (P : PhyslibColdAtoms.Scattering.Space3),
            q P *
              PhyslibColdAtoms.Scattering.selWeight p p' V
                ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ) /
          ∫ (P : PhyslibColdAtoms.Scattering.Space3),
            PhyslibColdAtoms.Scattering.selWeight p p' V
              ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ) :
  ∃ α,
    ∀ᶠ (t : ℝ) in Filter.atTop,
      S <
        PhyslibColdAtoms.Scattering.pulsedCHSH M B ρ P₀ t
          (fun P => ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t) (F P))) p p' V α
          (α + Real.pi / 2) (3 * Real.pi / 4) (5 * Real.pi / 4)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `hF : Continuous F`
- `hF2 : MeasureTheory.Integrable (fun P => ‖F P‖ ^ 2) ρ`
- `hV : MeasurableSet V`
- `hκ : 0 < κ`
- `cq : Continuous q`
- `q0 : ∀ (P : PhyslibColdAtoms.Scattering.Space3), 0 ≤ q P`
- `hq2 : MeasureTheory.Integrable (fun P => q P * ‖F P‖ ^ 2) ρ`
- `hq : ∀ (P x : PhyslibColdAtoms.Scattering.Space3), x ∈ V → PhyslibColdAtoms.Scattering.pairPrice M B κ P₀ (p' - p) P x ≤ q P`
- `h0 : 0 < ∫ (P : PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.selWeight p p' V ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ`
- `hS : S < 2 * √2 * ((1 + κ) * (2 * ‖∫ (P : PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.selOverlap p p' V ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ‖ / ∫ (P : PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.selWeight p p' V ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ) - κ) - (∫ (P : PhyslibColdAtoms.Scattering.Space3), q P * PhyslibColdAtoms.Scattering.selWeight p p' V ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ) / ∫ (P : PhyslibColdAtoms.Scattering.Space3), PhyslibColdAtoms.Scattering.selWeight p p' V ↑↑((PhyslibColdAtoms.Scattering.LongTail.scatteringOperator hR hD) (F P)) ∂ρ`

### `PhyslibColdAtoms.Scattering.LongTail.pulsed_pair_chsh`

**Two small selections and real pulses.** The pair has any wave `φ(P, K)`, below `b P` for each total momentum. If the pulses
cost at most `q P` for the total momentum `P` and small offsets, `S` comes as close as one likes to `2√2` times the contrast, less
the mean of `q` over the pairs in the two directions.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.pulsed_pair_chsh {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hR : L.core < R) (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6)
  (M : PhyslibColdAtoms.Scattering.TwoMasses) (B : PhyslibColdAtoms.Scattering.BraggLasers)
  {ρ : MeasureTheory.Measure PhyslibColdAtoms.Scattering.Space3}
  {φ : PhyslibColdAtoms.Scattering.Space3 → PhyslibColdAtoms.Scattering.Space3 → ℂ}
  (h : PhyslibColdAtoms.Scattering.IsPairWave ρ φ) {b : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (hb2 : MeasureTheory.Integrable (fun P => b P ^ 2) ρ)
  (hφ : ∀ (P K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ≤ b P)
  (P₀ : PhyslibColdAtoms.Scattering.Space3) {k κ : ℝ} (hk : 0 < k) (hκ : 0 < κ)
  {n n' : ↑PhyslibColdAtoms.Scattering.Direction} {q : PhyslibColdAtoms.Scattering.Space3 → ℝ}
  (cq : Continuous q) (q0 : ∀ (P : PhyslibColdAtoms.Scattering.Space3), 0 ≤ q P)
  (hq2 :
    MeasureTheory.Integrable
      (fun P => q P * ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ^ 2) ρ)
  (hqb : MeasureTheory.Integrable (fun P => q P * b P ^ 2) ρ) {r : ℝ} (hr : 0 < r)
  (hq :
    ∀ (P x : PhyslibColdAtoms.Scattering.Space3),
      ‖x‖ < r → PhyslibColdAtoms.Scattering.pairPrice M B κ P₀ (k • ↑n' - k • ↑n) P x ≤ q P)
  (h0 :
    0 <
      PhyslibColdAtoms.Scattering.branchWeight ρ (fun P => L.outMomenta (φ P) (k • ↑n)) fun P =>
        L.outMomenta (φ P) (k • ↑n'))
  {«δ» : ℝ} (hδ : 0 < «δ») :
  ∃ η₀ > 0,
    ∀ η ∈ Set.Ioo 0 η₀,
      ∃ α,
        ∀ᶠ (t : ℝ) in Filter.atTop,
          (2 * √2 *
                  (((1 + κ) *
                      PhyslibColdAtoms.Scattering.visibility ρ
                        (fun P => L.outMomenta (φ P) (k • ↑n)) fun P =>
                        L.outMomenta (φ P) (k • ↑n')) -
                    κ) -
                (∫ (P : PhyslibColdAtoms.Scattering.Space3),
                    q P *
                      (‖L.outMomenta (φ P) (k • ↑n)‖ ^ 2 + ‖L.outMomenta (φ P) (k • ↑n')‖ ^ 2) ∂ρ) /
                  PhyslibColdAtoms.Scattering.branchWeight ρ (fun P => L.outMomenta (φ P) (k • ↑n))
                    fun P => L.outMomenta (φ P) (k • ↑n')) -
              «δ» <
            PhyslibColdAtoms.Scattering.pulsedCHSH M B ρ P₀ t
              (fun P =>
                ↑↑((PhyslibColdAtoms.Scattering.LongTail.flight hR hD ⋯ t)
                      (MeasureTheory.MemLp.toLp (φ P) ⋯)))
              (k • ↑n) (k • ↑n') (Metric.ball 0 η) α (α + Real.pi / 2) (3 * Real.pi / 4)
              (5 * Real.pi / 4)
```

Hypotheses:

- `hR : L.core < R`
- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `h : PhyslibColdAtoms.Scattering.IsPairWave ρ φ`
- `hb2 : MeasureTheory.Integrable (fun P => b P ^ 2) ρ`
- `hφ : ∀ (P K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ≤ b P`
- `hk : 0 < k`
- `hκ : 0 < κ`
- `cq : Continuous q`
- `q0 : ∀ (P : PhyslibColdAtoms.Scattering.Space3), 0 ≤ q P`
- `hq2 : MeasureTheory.Integrable (fun P => q P * ∫ (K : PhyslibColdAtoms.Scattering.Space3), ‖φ P K‖ ^ 2) ρ`
- `hqb : MeasureTheory.Integrable (fun P => q P * b P ^ 2) ρ`
- `hr : 0 < r`
- `hq : ∀ (P x : PhyslibColdAtoms.Scattering.Space3), ‖x‖ < r → PhyslibColdAtoms.Scattering.pairPrice M B κ P₀ (k • ↑n' - k • ↑n) P x ≤ q P`
- `h0 : 0 < PhyslibColdAtoms.Scattering.branchWeight ρ (fun P => L.outMomenta (φ P) (k • ↑n)) fun P => L.outMomenta (φ P) (k • ↑n')`
- `hδ : 0 < «δ»`
