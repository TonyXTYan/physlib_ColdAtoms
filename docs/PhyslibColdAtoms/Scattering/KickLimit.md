# Measurability of a Bragg output across a momentum window

Module `PhyslibColdAtoms.Scattering.KickLimit`, source [`PhyslibColdAtoms/Scattering/KickLimit.lean`](../../../PhyslibColdAtoms/Scattering/KickLimit.lean).

## Overview

The finite ladder has a matrix exponential which depends continuously on
the diagonal frequencies. At each momentum the finite evolutions converge
in norm to the infinite ladder evolution. Passing to one coordinate gives
a measurable amplitude that can be integrated over a momentum window.

## Key results

* `measurable_rung` gives measurability at any fixed nonnegative time
  from a common finitely supported initial state.
* `measurable_port` applies this to the second output of a splitting pulse
  from either input mode.

## Hypotheses

Every diagonal frequency is measurable in the momentum label. The strength
and phase of the drive are constant. Each labelled state is a strong solution
of the full ladder equation.

### `PhyslibColdAtoms.Scattering.measurable_rung`

A fixed rung is measurable in the parameter of the diagonal frequencies.
The initial state only has to vanish outside a common finite interval.

```lean
theorem PhyslibColdAtoms.Scattering.measurable_rung.{u_1} {X : Type u_1} [MeasurableSpace X] {ω : X → ℤ → ℝ}
  {Ω φ : ℝ} {ψ : X → ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hω : ∀ (n : ℤ), Measurable fun k => ω k n)
  (hψ : ∀ (k : X), PhyslibQuantumMechanics.Bragg.IsLadderSolution (ω k) Ω φ (ψ k))
  {v : ↥PhyslibQuantumMechanics.Bragg.Ladder} (hi : ∀ (k : X), ψ k 0 = v) {l u : ℤ} (hl : l < u)
  (hs : ∀ i ∉ Set.Icc l u, ↑v i = 0) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) : Measurable fun k => ↑(ψ k t) n
```

Hypotheses:

- `hω : ∀ (n : ℤ), Measurable fun k => ω k n`
- `hψ : ∀ (k : X), PhyslibQuantumMechanics.Bragg.IsLadderSolution (ω k) Ω φ (ψ k)`
- `hi : ∀ (k : X), ψ k 0 = v`
- `hl : l < u`
- `hs : ∀ i ∉ Set.Icc l u, ↑v i = 0`
- `ht : 0 ≤ t`

### `PhyslibColdAtoms.Scattering.measurable_port`

A splitting pulse from either input gives a measurable amplitude in port one.

```lean
theorem PhyslibColdAtoms.Scattering.measurable_port.{u_1} {X : Type u_1} [MeasurableSpace X] {ω : X → ℤ → ℝ}
  {Ω φ : ℝ} {ψ : X → ℝ → ↥PhyslibQuantumMechanics.Bragg.Ladder}
  (hω : ∀ (n : ℤ), Measurable fun k => ω k n)
  (hψ : ∀ (k : X), PhyslibQuantumMechanics.Bragg.IsLadderSolution (ω k) Ω φ (ψ k)) (j : Fin 2)
  (hi : ∀ (k : X), ψ k 0 = PhyslibQuantumMechanics.Bragg.embed (Pi.single j 1)) :
  Measurable fun k => ↑(ψ k (25 * Real.pi)) 1
```

Hypotheses:

- `hω : ∀ (n : ℤ), Measurable fun k => ω k n`
- `hψ : ∀ (k : X), PhyslibQuantumMechanics.Bragg.IsLadderSolution (ω k) Ω φ (ψ k)`
- `hi : ∀ (k : X), ψ k 0 = PhyslibQuantumMechanics.Bragg.embed (Pi.single j 1)`
