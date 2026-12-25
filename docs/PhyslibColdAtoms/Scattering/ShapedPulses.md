# Bragg pulses of any shape in a Bell test

Module `PhyslibColdAtoms.Scattering.ShapedPulses`, source [`PhyslibColdAtoms/Scattering/ShapedPulses.lean`](../../../PhyslibColdAtoms/Scattering/ShapedPulses.lean).

## Overview

`PulseShape` in `physlib_QuantumMechanics` is a pulse whose Rabi frequency changes in time, and `PulseSensitivity` bounds what a detuning
does to it. Here these bounds are put into the words of `PacketBell`: the bias and the turn of the measurement after the pulse.

## Key results

* `wholePulse` : the matrix of a whole pulse.
* `bias_wholePulse`, `turn_wholePulse` : its bias and turn. The laser phase enters as for the ideal splitter.
* `one_sub_re_mul_le`, `abs_im_mul_le` : **two atoms with opposite detunings and splitting pulses of the same shape** lose only the square of
  their biases, which is the fourth order of the detuning for exact areas. Two different pulses cost the square of their mismatch more.

### `PhyslibColdAtoms.Scattering.wholePulse`

**The matrix of a whole pulse** with the detuning `Δ` and the laser phase `φ`.

```lean
def PhyslibColdAtoms.Scattering.wholePulse (S : PhyslibQuantumMechanics.Bragg.PulseShape) (Δ φ : ℝ) :
  Matrix (Fin 2) (Fin 2) ℂ
```

Definition:

```lean
noncomputable def wholePulse (Δ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := S.matrix Δ φ S.duration
```

### `PhyslibColdAtoms.Scattering.wholePulse_mem`

```lean
theorem PhyslibColdAtoms.Scattering.wholePulse_mem (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ φ : ℝ) : PhyslibColdAtoms.Scattering.wholePulse S Δ φ ∈ Matrix.unitaryGroup (Fin 2) ℂ
```

### `PhyslibColdAtoms.Scattering.wholePulse_square`

For a square pulse it is the matrix that is known in closed form.

```lean
theorem PhyslibColdAtoms.Scattering.wholePulse_square {Ω T : ℝ} (hΩ : 0 < Ω) (hT : 0 ≤ T) (Δ φ : ℝ) :
  PhyslibColdAtoms.Scattering.wholePulse (PhyslibQuantumMechanics.Bragg.PulseShape.square ⋯ hT) Δ
      φ =
    PhyslibQuantumMechanics.Bragg.pulse Ω Δ φ T
```

Hypotheses:

- `hΩ : 0 < Ω`
- `hT : 0 ≤ T`

### `PhyslibColdAtoms.Scattering.continuous_wholePulse`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_wholePulse.{u_1}
  (S : PhyslibQuantumMechanics.Bragg.PulseShape) {α : Type u_1} [TopologicalSpace α] {Δ : α → ℝ}
  (hΔ : Continuous Δ) (φ : ℝ) (i j : Fin 2) :
  Continuous fun a => PhyslibColdAtoms.Scattering.wholePulse S (Δ a) φ i j
```

Hypotheses:

- `hΔ : Continuous Δ`

### `PhyslibColdAtoms.Scattering.bias_wholePulse`

The bias doesn't depend on the laser phase.

```lean
theorem PhyslibColdAtoms.Scattering.bias_wholePulse (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ φ : ℝ) :
  PhyslibColdAtoms.Scattering.pulseBias (PhyslibColdAtoms.Scattering.wholePulse S Δ φ) = S.bias Δ
```

### `PhyslibColdAtoms.Scattering.turn_wholePulse`

The turn is the one of the ideal splitter times `S.turn Δ`.

```lean
theorem PhyslibColdAtoms.Scattering.turn_wholePulse (S : PhyslibQuantumMechanics.Bragg.PulseShape)
  (Δ φ : ℝ) :
  PhyslibColdAtoms.Scattering.pulseTurn (PhyslibColdAtoms.Scattering.wholePulse S Δ φ) =
    PhyslibColdAtoms.Scattering.pulseTurn (PhyslibQuantumMechanics.Bragg.splitter φ) * S.turn Δ
```

### `PhyslibColdAtoms.Scattering.one_sub_re_mul_le`

Two atoms: the common coherence loses at most half the squares of the biases, and half the square of the sum of the detunings times
the duration and of the mismatch of the two pulses.

```lean
theorem PhyslibColdAtoms.Scattering.one_sub_re_mul_le {S S' : PhyslibQuantumMechanics.Bragg.PulseShape}
  (h : S.duration = S'.duration) (a b : ℝ) :
  0 ≤ 1 - (S.turn a * S'.turn b).re ∧
    1 - (S.turn a * S'.turn b).re ≤
      (S.bias a ^ 2 + S'.bias b ^ 2) / 2 + (|a + b| * S.duration + S.mismatch S') ^ 2 / 2
```

Hypotheses:

- `h : S.duration = S'.duration`

### `PhyslibColdAtoms.Scattering.abs_im_mul_le`

```lean
theorem PhyslibColdAtoms.Scattering.abs_im_mul_le {S S' : PhyslibQuantumMechanics.Bragg.PulseShape}
  (h : S.duration = S'.duration) (a b : ℝ) :
  |(S.turn a * S'.turn b).im| ≤ |a + b| * S.duration + S.mismatch S'
```

Hypotheses:

- `h : S.duration = S'.duration`
