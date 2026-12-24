# Critical temperature and condensed fraction in a harmonic trap

Module `PhyslibColdAtoms.BoseGas.CriticalTemperature`, source [`PhyslibColdAtoms/BoseGas/CriticalTemperature.lean`](../../../PhyslibColdAtoms/BoseGas/CriticalTemperature.lean).

## Overview

`N` bosons without interactions in a harmonic trap at temperature `Θ` (a real number, `Θ > 0`).
Each level holds its Bose occupation, and the chemical potential is fixed by the number of atoms.

## Key results

* `criticalTemp` : `k_B T_c = ħ (N ∏ ωᵢ / ζ(d))^{1/d}`.
* `tendsto_condensedFraction` : in a fixed trap with `Θ = τ T_c(N)`, the fraction of atoms in the
  lowest level tends to `max 0 (1 - τᵈ)` as `N → ∞`; in space this is `1 - (T/T_c)³`.
* `tendsto_saturated` : the excited levels hold at most `ζ(d) (k_BΘ)ᵈ / ∏ ħωᵢ` atoms for `k_BΘ`
  large compared with every `ħωᵢ`.
* `criticalTemp_two`, `criticalTemp_three_bounds` : `k_B T_c = (√6/π) ħ (N ω₁ω₂)^{1/2}` in the plane
  and `0.940 < k_B T_c / (ħ (N ω₁ω₂ω₃)^{1/3}) < 0.941` in space.

No density of states is assumed: see `PhyslibColdAtoms.tendsto_excited`.

### `PhyslibColdAtoms.HarmonicTrap.spacing`

Level spacings in units of `k_BΘ`: `xᵢ = ħωᵢ / k_BΘ`.

```lean
def PhyslibColdAtoms.HarmonicTrap.spacing {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (Θ : ℝ) (i : Fin d) : ℝ
```

Definition:

```lean
noncomputable def spacing (Θ : ℝ) (i : Fin d) : ℝ := T.quantum i / (kB.val * Θ)
```

### `PhyslibColdAtoms.HarmonicTrap.spacing_pos`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.spacing_pos {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) {Θ : ℝ} (hΘ : 0 < Θ) (i : Fin d) : 0 < T.spacing kB Θ i
```

Hypotheses:

- `hΘ : 0 < Θ`

### `PhyslibColdAtoms.HarmonicTrap.excitation_spacing`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.excitation_spacing {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (Θ : ℝ) (n : Fin d → ℕ) :
  PhyslibColdAtoms.excitation (T.spacing kB Θ) n = (T.energy n - T.groundEnergy) / (kB.val * Θ)
```

### `PhyslibColdAtoms.HarmonicTrap.occupation_spacing`

The occupations used here are the Bose occupations `1/(e^{(E - μ)/k_BΘ} - 1)`, with the fugacity
`z = e^{(μ - E₀)/k_BΘ}` measured from the lowest level.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.occupation_spacing {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (Θ μ : ℝ) (n : Fin d → ℕ) :
  PhyslibColdAtoms.occupation (T.spacing kB Θ) (Real.exp ((μ - T.groundEnergy) / (kB.val * Θ))) n =
    PhyslibColdAtoms.bose ((T.energy n - μ) / (kB.val * Θ))
```

### `PhyslibColdAtoms.HarmonicTrap.condensedFraction`

Fraction of `N` atoms that sit in the lowest level at temperature `Θ`.

```lean
def PhyslibColdAtoms.HarmonicTrap.condensedFraction {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (N Θ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def condensedFraction (N Θ : ℝ) : ℝ :=
  fugacity (T.spacing kB Θ) N / (1 - fugacity (T.spacing kB Θ) N) / N
```

### `PhyslibColdAtoms.HarmonicTrap.criticalTemp`

The critical temperature, `k_B T_c = ħ (N ∏ ωᵢ / ζ(d))^{1/d}`.

```lean
def PhyslibColdAtoms.HarmonicTrap.criticalTemp {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (N : ℝ) : ℝ
```

Definition:

```lean
noncomputable def criticalTemp (N : ℝ) : ℝ :=
  ℏ / kB.val * (N * (∏ i, T.ω i) / zetaSum d) ^ ((d : ℝ)⁻¹)
```

### `PhyslibColdAtoms.HarmonicTrap.prod_ω_pos`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.prod_ω_pos {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d) :
  0 < ∏ i, T.ω i
```

### `PhyslibColdAtoms.HarmonicTrap.criticalTemp_pos`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.criticalTemp_pos {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (hd : 2 ≤ d) {N : ℝ} (hN : 0 < N) : 0 < T.criticalTemp kB N
```

Hypotheses:

- `hd : 2 ≤ d`
- `hN : 0 < N`

### `PhyslibColdAtoms.HarmonicTrap.criticalTemp_pow`

At the critical temperature the excited levels are just full:
`ζ(d) (k_B T_c)ᵈ = N ∏ ħωᵢ`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.criticalTemp_pow {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (hd : 2 ≤ d) {N : ℝ} (hN : 0 ≤ N) :
  PhyslibColdAtoms.zetaSum d * (kB.val * T.criticalTemp kB N) ^ d = N * ∏ i, T.quantum i
```

Hypotheses:

- `hd : 2 ≤ d`
- `hN : 0 ≤ N`

### `PhyslibColdAtoms.HarmonicTrap.tendsto_criticalTemp`

```lean
theorem PhyslibColdAtoms.HarmonicTrap.tendsto_criticalTemp {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (hd : 2 ≤ d) :
  Filter.Tendsto (fun N => T.criticalTemp kB ↑N) Filter.atTop Filter.atTop
```

Hypotheses:

- `hd : 2 ≤ d`

### `PhyslibColdAtoms.HarmonicTrap.tendsto_condensedFraction`

**Condensed fraction.** Put `N` atoms in a fixed trap at `τ` times their critical temperature.
As `N → ∞` the fraction in the lowest level tends to `1 - τᵈ` for `τ ≤ 1` and to `0` for `τ ≥ 1`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.tendsto_condensedFraction {d : ℕ}
  (T : PhyslibColdAtoms.HarmonicTrap d) (kB : BoltzmannConstant) (hd : 2 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
  Filter.Tendsto (fun N => T.condensedFraction kB (↑N) (τ * T.criticalTemp kB ↑N)) Filter.atTop
    (nhds (max 0 (1 - τ ^ d)))
```

Hypotheses:

- `hd : 2 ≤ d`
- `hτ : 0 < τ`

### `PhyslibColdAtoms.HarmonicTrap.tendsto_saturated`

**Saturation of the excited levels**: they hold at most `ζ(d) ∏ᵢ (k_BΘ/ħωᵢ)` atoms at high
temperature, whatever the total number.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.tendsto_saturated {d : ℕ} (T : PhyslibColdAtoms.HarmonicTrap d)
  (kB : BoltzmannConstant) (hd : 2 ≤ d) :
  Filter.Tendsto (fun Θ => PhyslibColdAtoms.excited (T.spacing kB Θ) 1 / (kB.val * Θ) ^ d)
    Filter.atTop (nhds (PhyslibColdAtoms.zetaSum d / ∏ i, T.quantum i))
```

Hypotheses:

- `hd : 2 ≤ d`

## Two and three dimensions

### `PhyslibColdAtoms.HarmonicTrap.criticalTemp_two`

**In the plane**: `k_B T_c = (√6/π) ħ √(N ω₁ ω₂)`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.criticalTemp_two (kB : BoltzmannConstant)
  (T : PhyslibColdAtoms.HarmonicTrap 2) {N : ℝ} (hN : 0 ≤ N) :
  kB.val * T.criticalTemp kB N = √6 / Real.pi * (↑Constants.ℏ * √(N * (T.ω 0 * T.ω 1)))
```

Hypotheses:

- `hN : 0 ≤ N`

### `PhyslibColdAtoms.HarmonicTrap.criticalTemp_three_bounds`

**In space**: `k_B T_c ≈ 0.94 ħ (N ω₁ ω₂ ω₃)^{1/3}`.

```lean
theorem PhyslibColdAtoms.HarmonicTrap.criticalTemp_three_bounds (kB : BoltzmannConstant)
  (T : PhyslibColdAtoms.HarmonicTrap 3) {N : ℝ} (hN : 0 < N) :
  0.94 * (↑Constants.ℏ * (N * (T.ω 0 * T.ω 1 * T.ω 2)) ^ 3⁻¹) < kB.val * T.criticalTemp kB N ∧
    kB.val * T.criticalTemp kB N < 0.941 * (↑Constants.ℏ * (N * (T.ω 0 * T.ω 1 * T.ω 2)) ^ 3⁻¹)
```

Hypotheses:

- `hN : 0 < N`
