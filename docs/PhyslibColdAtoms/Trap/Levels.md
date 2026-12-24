# Levels of an anisotropic harmonic trap

Module `PhyslibColdAtoms.Trap.Levels`, source [`PhyslibColdAtoms/Trap/Levels.lean`](../../../PhyslibColdAtoms/Trap/Levels.lean).

## Overview

A trap in `d` dimensions with frequencies `ωᵢ` is `d` of Physlib's one-dimensional oscillators, one
along each axis. Its levels are labelled by `n : Fin d → ℕ` with energy `∑ (nᵢ + 1/2) ħωᵢ`.

## Key results

* `wave_tise` : the product of the one-dimensional levels solves the stationary equation of the
  trap with this energy.
* `numLevels_ge`, `numLevels_le` : with `E₀ = ½ ∑ ħωᵢ` the lowest energy,
  `(E - E₀)ᵈ ≤ d! ∏ ħωᵢ · numLevels E ≤ (E + E₀)ᵈ`.
* `tendsto_numLevels`, `tendsto_numLevels_three` : `numLevels E / Eᵈ → 1 / (d! ∏ ħωᵢ)`, so
  `E³ / (6 ħ³ ω₁ ω₂ ω₃)` in space.
* `ncard_shell_three`, `six_mul_numLevels_round` : a round trap has `(N+1)(N+2)/2` levels with `N` quanta
  (from `physlib_QuantumMechanics`) and `(N+1)(N+2)(N+3)/6` with at most `N`.

That the products are all the levels of the trap, each counted with its multiplicity, is proved in
`PhyslibColdAtoms.Trap.AllLevels`.

### `PhyslibColdAtoms.HarmonicTrap`

A harmonic trap for one atom of mass `m`, with a frequency `ωᵢ` along each of `d` axes.

```lean
structure PhyslibColdAtoms.HarmonicTrap (d : ℕ) : Type
```

Definition:

```lean
structure HarmonicTrap (d : ℕ) where
  /-- Mass of the atom. -/
  m : ℝ
  /-- Angular frequency along each axis. -/
  ω : Fin d → ℝ
  hm : 0 < m
  hω : ∀ i, 0 < ω i
```

### `PhyslibColdAtoms.HarmonicTrap.axis`

The one-dimensional oscillator along axis `i`.

```lean
def PhyslibColdAtoms.HarmonicTrap.axis {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (i : Fin d) :
  QuantumMechanics.OneDimension.HarmonicOscillator
```

Definition:

```lean
def axis (i : Fin d) : HarmonicOscillator := ⟨T.m, T.ω i, T.hω i, T.hm⟩
```

### `PhyslibColdAtoms.HarmonicTrap.quantum`

The quantum `ħωᵢ`.

```lean
def PhyslibColdAtoms.HarmonicTrap.quantum {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (i : Fin d) : ℝ
```

Definition:

```lean
noncomputable def quantum (i : Fin d) : ℝ := ℏ * T.ω i
```

### `PhyslibColdAtoms.HarmonicTrap.quantum_pos`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.quantum_pos {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (i : Fin d) : 0 < T.quantum i
```

### `PhyslibColdAtoms.HarmonicTrap.energy`

Energy of the level with `nᵢ` quanta along axis `i`: the sum of the energies of the axes.

```lean
def PhyslibColdAtoms.HarmonicTrap.energy {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (n : Fin d → ℕ) :
  ℝ
```

Definition:

```lean
noncomputable def energy (n : Fin d → ℕ) : ℝ := ∑ i, (T.axis i).eigenValue (n i)
```

### `PhyslibColdAtoms.HarmonicTrap.groundEnergy`

The lowest energy, `½ ∑ ħωᵢ`.

```lean
def PhyslibColdAtoms.HarmonicTrap.groundEnergy {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) : ℝ
```

Definition:

```lean
noncomputable def groundEnergy : ℝ := (∑ i, T.quantum i) / 2
```

### `PhyslibColdAtoms.HarmonicTrap.energy_eq`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.energy_eq {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) : T.energy n = T.groundEnergy + PhyslibColdAtoms.excitation T.quantum n
```

### `PhyslibColdAtoms.HarmonicTrap.groundEnergy_eq_energy_zero`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.groundEnergy_eq_energy_zero {d : ℕ}
  (T : PhyslibColdAtoms.HarmonicTrap d) : T.groundEnergy = T.energy 0
```

### `PhyslibColdAtoms.HarmonicTrap.groundEnergy_nonneg`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.groundEnergy_nonneg {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) :
  0 ≤ T.groundEnergy
```

## A. The product waves

### `PhyslibColdAtoms.HarmonicTrap.wave`

The wave with `nᵢ` quanta along axis `i`: a product of one-dimensional levels.

```lean
def PhyslibColdAtoms.HarmonicTrap.wave {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (n : Fin d → ℕ)
  (x : Fin d → ℝ) : ℂ
```

Definition:

```lean
noncomputable def wave (n : Fin d → ℕ) (x : Fin d → ℝ) : ℂ :=
  ∏ i, (T.axis i).eigenfunction (n i) (x i)
```

### `PhyslibColdAtoms.HarmonicTrap.hamiltonian`

The Hamiltonian `∑ᵢ (-ħ²/2m ∂ᵢ² + ½ m ωᵢ² xᵢ²)`: each axis acts on its own coordinate with the
others held fixed.

```lean
def PhyslibColdAtoms.HarmonicTrap.hamiltonian {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ
```

Definition:

```lean
noncomputable def hamiltonian (ψ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ i, (T.axis i).schrodingerOperator (fun y => ψ (Function.update x i y)) (x i)
```

### `PhyslibColdAtoms.HarmonicTrap.schrodinger_const_mul`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.schrodinger_const_mul
  (Q : QuantumMechanics.OneDimension.HarmonicOscillator) (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
  Q.schrodingerOperator (fun y => c * f y) y = c * Q.schrodingerOperator f y
```

### `PhyslibColdAtoms.HarmonicTrap.prod_update`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.prod_update {d : ℕ} (f : Fin d → ℝ → ℂ) (x : Fin d → ℝ) (i : Fin d)
  (y : ℝ) : ∏ j, f j (Function.update x i y j) = (∏ j ∈ Finset.univ.erase i, f j (x j)) * f i y
```

### `PhyslibColdAtoms.HarmonicTrap.wave_tise`

**The product waves are stationary states of the trap.**

```lean
theorem PhyslibColdAtoms.HarmonicTrap.wave_tise {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (n : Fin d → ℕ) (x : Fin d → ℝ) : T.hamiltonian (T.wave n) x = ↑(T.energy n) * T.wave n x
```

## B. How many levels lie below an energy

### `PhyslibColdAtoms.HarmonicTrap.numLevels`

Number of levels with energy at most `E`.

```lean
def PhyslibColdAtoms.HarmonicTrap.numLevels {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (E : ℝ) : ℕ
```

Definition:

```lean
noncomputable def numLevels (E : ℝ) : ℕ := {n | T.energy n ≤ E}.ncard
```

### `PhyslibColdAtoms.HarmonicTrap.numLevels_eq`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.numLevels_eq {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) (E : ℝ) :
  T.numLevels E = PhyslibColdAtoms.count T.quantum (E - T.groundEnergy)
```

### `PhyslibColdAtoms.HarmonicTrap.numLevels_ge`

**Lower bound**: `(E - E₀)ᵈ / (d! ∏ ħωᵢ) ≤ numLevels E`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.numLevels_ge {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) {E : ℝ}
  (hE : T.groundEnergy ≤ E) :
  (E - T.groundEnergy) ^ d / (↑d.factorial * ∏ i, T.quantum i) ≤ ↑(T.numLevels E)
```

Hypotheses:

- `hE : T.groundEnergy ≤ E`

### `PhyslibColdAtoms.HarmonicTrap.numLevels_le`

**Upper bound**: `numLevels E ≤ (E + E₀)ᵈ / (d! ∏ ħωᵢ)`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.numLevels_le {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) {E : ℝ}
  (hE : T.groundEnergy ≤ E) :
  ↑(T.numLevels E) ≤ (E + T.groundEnergy) ^ d / (↑d.factorial * ∏ i, T.quantum i)
```

Hypotheses:

- `hE : T.groundEnergy ≤ E`

### `PhyslibColdAtoms.HarmonicTrap.tendsto_numLevels`

**High energies**: `numLevels E / Eᵈ → 1 / (d! ∏ ħωᵢ)`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.tendsto_numLevels {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) :
  Filter.Tendsto (fun E => ↑(T.numLevels E) / E ^ d) Filter.atTop
    (nhds (1 / (↑d.factorial * ∏ i, T.quantum i)))
```

### `PhyslibColdAtoms.HarmonicTrap.tendsto_numLevels_three`

**In space**: `numLevels E / E³ → 1 / (6 ħ³ ω₁ ω₂ ω₃)`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.tendsto_numLevels_three (T : PhyslibColdAtoms.HarmonicTrap 3) :
  Filter.Tendsto (fun E => ↑(T.numLevels E) / E ^ 3) Filter.atTop
    (nhds (1 / (6 * ↑Constants.ℏ ^ 3 * (T.ω 0 * T.ω 1 * T.ω 2))))
```

### `PhyslibColdAtoms.HarmonicTrap.numLevels_three_bounds`

**Both bounds in space**, cleared of the denominator.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.numLevels_three_bounds (T : PhyslibColdAtoms.HarmonicTrap 3) {E : ℝ}
  (hE : T.groundEnergy ≤ E) :
  (E - T.groundEnergy) ^ 3 ≤ 6 * ↑Constants.ℏ ^ 3 * (T.ω 0 * T.ω 1 * T.ω 2) * ↑(T.numLevels E) ∧
    6 * ↑Constants.ℏ ^ 3 * (T.ω 0 * T.ω 1 * T.ω 2) * ↑(T.numLevels E) ≤ (E + T.groundEnergy) ^ 3
```

Hypotheses:

- `hE : T.groundEnergy ≤ E`

## C. The round trap

### `PhyslibColdAtoms.HarmonicTrap.ncard_shell_three`

A round trap has `(N+1)(N+2)/2` levels with `N` quanta.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.ncard_shell_three (N : ℕ) :
  {n | ∑ i, n i = N}.ncard = (N + 1) * (N + 2) / 2
```

### `PhyslibColdAtoms.HarmonicTrap.six_mul_numLevels_round`

A round trap has `(N+1)(N+2)(N+3)/6` levels with at most `N` quanta.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.six_mul_numLevels_round (T : PhyslibColdAtoms.HarmonicTrap 3)
  (hr : ∀ (i : Fin 3), T.ω i = T.ω 0) (N : ℕ) :
  6 * T.numLevels (T.groundEnergy + ↑N * (↑Constants.ℏ * T.ω 0)) = (N + 1) * (N + 2) * (N + 3)
```

Hypotheses:

- `hr : ∀ (i : Fin 3), T.ω i = T.ω 0`
