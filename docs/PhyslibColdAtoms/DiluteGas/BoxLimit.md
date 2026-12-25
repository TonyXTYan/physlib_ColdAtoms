# `N` atoms in a large box have the coupling `4πħ²a/m`

Module `PhyslibColdAtoms.DiluteGas.BoxLimit`, source [`PhyslibColdAtoms/DiluteGas/BoxLimit.lean`](../../../PhyslibColdAtoms/DiluteGas/BoxLimit.lean).

## Overview

The lowest energy `E₀(N, ℓ)` of `N` bosons in a cube of side `ℓ`, with a repulsion of short range and any
strength, or with a hard core, obeys

  `ℓ³ E₀(N, ℓ) → (g/2) N(N-1)`, `g = 4πħ²a/m`,

when the box grows. This is the energy that the contact interaction with the coupling `g` gives to `N`
atoms in one constant state. The coupling is that of the scattering length of two atoms, not the Born
value `∫V d³x`. Here it is proved for any number of atoms, for the true many-body energy, without
assuming that the atoms share a state.

The number `N` is fixed while the box grows. A gas of any number
of atoms at a low density is in `GasEnergy`, where the bound from below is proved.

## Key results

* `boxGround` : the lowest energy of `N` bosons in the cube, as an infimum.
* `tendsto_boxGround` : **the limit above.**

### `PhyslibColdAtoms.DiluteGas.boxEnergies`

The energies that `N` bosons can have in the cube of side `ℓ`: waves that do not change under
exchange, with norm one.

```lean
def PhyslibColdAtoms.DiluteGas.boxEnergies (m : ℝ) (S : PhyslibColdAtoms.Scattering.ShortRange) (N : ℕ)
  (ℓ : ℝ) : Set ℝ
```

Definition:

```lean
def boxEnergies (m : ℝ) (S : ShortRange) (N : ℕ) (ℓ : ℝ) : Set ℝ :=
  {E | ∃ Ψ : (Fin N → Pos 3) → ℂ, IsWave S Ψ ∧ (∀ (σ : Equiv.Perm (Fin N)) X, Ψ (X ∘ σ) = Ψ X) ∧
    ∫ X in boxes (Fin N) ℓ, ‖Ψ X‖ ^ 2 = 1 ∧ boxEnergy m S ℓ Ψ = E}
```

### `PhyslibColdAtoms.DiluteGas.boxGround`

**The lowest energy of `N` bosons in the cube**, as an infimum.

```lean
def PhyslibColdAtoms.DiluteGas.boxGround (m : ℝ) (S : PhyslibColdAtoms.Scattering.ShortRange) (N : ℕ)
  (ℓ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def boxGround (m : ℝ) (S : ShortRange) (N : ℕ) (ℓ : ℝ) : ℝ := sInf (boxEnergies m S N ℓ)
```

## A. Waves of any norm

### `PhyslibColdAtoms.DiluteGas.IsWave.const_mul`

```lean
theorem PhyslibColdAtoms.DiluteGas.IsWave.const_mul.{u_1} {S : PhyslibColdAtoms.Scattering.ShortRange}
  {ι : Type u_1} [Fintype ι] {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) (c : ℂ) :
  PhyslibColdAtoms.DiluteGas.IsWave S fun X => c * Ψ X
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`

### `PhyslibColdAtoms.DiluteGas.atomDensity_const_mul`

```lean
theorem PhyslibColdAtoms.DiluteGas.atomDensity_const_mul.{u_1} {S : PhyslibColdAtoms.Scattering.ShortRange}
  {ι : Type u_1} [Fintype ι] [DecidableEq ι] {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) (c : ℂ) (i : ι)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.atomDensity S (fun X => c * Ψ X) i X =
    ‖c‖ ^ 2 * PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`

### `PhyslibColdAtoms.DiluteGas.boxEnergy_const_mul`

```lean
theorem PhyslibColdAtoms.DiluteGas.boxEnergy_const_mul.{u_1} {S : PhyslibColdAtoms.Scattering.ShortRange}
  {ℓ m : ℝ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  (c : ℂ) :
  (PhyslibColdAtoms.DiluteGas.boxEnergy m S ℓ fun X => c * Ψ X) =
    ‖c‖ ^ 2 * PhyslibColdAtoms.DiluteGas.boxEnergy m S ℓ Ψ
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`

### `PhyslibColdAtoms.DiluteGas.boxEnergy_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.boxEnergy_nonneg.{u_1} {S : PhyslibColdAtoms.Scattering.ShortRange}
  {ℓ m : ℝ} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (hm : 0 < m)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) : 0 ≤ PhyslibColdAtoms.DiluteGas.boxEnergy m S ℓ Ψ
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`

### `PhyslibColdAtoms.DiluteGas.div_mem_boxEnergies`

The energy of any symmetric wave, divided by its norm, is an energy of the bosons.

```lean
theorem PhyslibColdAtoms.DiluteGas.div_mem_boxEnergies {S : PhyslibColdAtoms.Scattering.ShortRange}
  {ℓ m : ℝ} {N : ℕ} {Ψ : (Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  (hs : ∀ (σ : Equiv.Perm (Fin N)) (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3), Ψ (X ∘ ⇑σ) = Ψ X)
  (hn :
    0 <
      ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3) in
        PhyslibColdAtoms.DiluteGas.boxes (Fin N) ℓ, ‖Ψ X‖ ^ 2) :
  PhyslibColdAtoms.DiluteGas.boxEnergy m S ℓ Ψ /
      ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3) in
        PhyslibColdAtoms.DiluteGas.boxes (Fin N) ℓ, ‖Ψ X‖ ^ 2 ∈
    PhyslibColdAtoms.DiluteGas.boxEnergies m S N ℓ
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hs : ∀ (σ : Equiv.Perm (Fin N)) (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3), Ψ (X ∘ ⇑σ) = Ψ X`
- `hn : 0 < ∫ (X : Fin N → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes (Fin N) ℓ, ‖Ψ X‖ ^ 2`

### `PhyslibColdAtoms.DiluteGas.bddBelow_boxEnergies`

The energies are bounded from below.

```lean
theorem PhyslibColdAtoms.DiluteGas.bddBelow_boxEnergies {S : PhyslibColdAtoms.Scattering.ShortRange}
  {ℓ m : ℝ} {N : ℕ} (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) :
  BddBelow (PhyslibColdAtoms.DiluteGas.boxEnergies m S N ℓ)
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`

## B. The two bounds

### `PhyslibColdAtoms.DiluteGas.boxGround_le`

**From above**: the lowest energy is at most that of the product wave.

```lean
theorem PhyslibColdAtoms.DiluteGas.boxGround_le {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ m : ℝ}
  {N : ℕ} (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {η : ℝ} (hη : 0 < η)
  (hη4 : 4 * η < 1) (hℓ : 0 < ℓ)
  (hn :
    ↑N ^ 2 * (4 / 3 * Real.pi * (PhyslibColdAtoms.DiluteGas.trialRange S η + 1) ^ 3 / ℓ ^ 3) < 1) :
  (PhyslibColdAtoms.DiluteGas.boxEnergies m S N ℓ).Nonempty ∧
    ℓ ^ 3 * PhyslibColdAtoms.DiluteGas.boxGround m S N ℓ ≤
      (PhyslibColdAtoms.DiluteGas.pairCoupling m S / 2 * (↑N * (↑N - 1)) * (1 / (1 - 4 * η)) ^ 2 +
          ↑Constants.ℏ ^ 2 / (2 * m) * ↑N ^ 3 * PhyslibColdAtoms.DiluteGas.slopeMass S η ^ 2 /
            ℓ ^ 3) /
        (1 -
          ↑N ^ 2 * (4 / 3 * Real.pi * (PhyslibColdAtoms.DiluteGas.trialRange S η + 1) ^ 3 / ℓ ^ 3))
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hℓ : 0 < ℓ`
- `hn : ↑N ^ 2 * (4 / 3 * Real.pi * (PhyslibColdAtoms.DiluteGas.trialRange S η + 1) ^ 3 / ℓ ^ 3) < 1`

### `PhyslibColdAtoms.DiluteGas.boxGround_ge`

**From below**, for the lowest energy.

```lean
theorem PhyslibColdAtoms.DiluteGas.boxGround_ge {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ m : ℝ}
  {N : ℕ} (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {R : ℝ} (hR : S.range < R)
  (hℓ : 2 * R ≤ ℓ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
  (hδ : 3 * S.scatteringLength * ↑N * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1)
  (hne : (PhyslibColdAtoms.DiluteGas.boxEnergies m S N ℓ).Nonempty) :
  PhyslibColdAtoms.DiluteGas.pairCoupling m S / 2 * (↑N * (↑N - 1)) *
      ((1 - ε) * (1 - 3 * S.scatteringLength * ↑N * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3))) *
        ((1 - 2 * R / ℓ) ^ 3 - (↑N - 2) * (4 / 3 * Real.pi * (R / ℓ) ^ 3))) ≤
    ℓ ^ 3 * PhyslibColdAtoms.DiluteGas.boxGround m S N ℓ
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hR : S.range < R`
- `hℓ : 2 * R ≤ ℓ`
- `hε : 0 < ε`
- `hε1 : ε ≤ 1`
- `hδ : 3 * S.scatteringLength * ↑N * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1`
- `hne : (PhyslibColdAtoms.DiluteGas.boxEnergies m S N ℓ).Nonempty`

## C. The limit of a large box

### `PhyslibColdAtoms.DiluteGas.tendsto_boxGround`

**The coupling `4πħ²a/m` for `N` atoms.** The lowest energy of `N` bosons in a cube of side `ℓ`, times
the volume, tends to `(g/2) N(N-1)` with `g = 4πħ²a/m`, for every repulsive potential of short range, of
any strength and with or without a hard core. Nothing is assumed about the state of the atoms.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_boxGround {S : PhyslibColdAtoms.Scattering.ShortRange} {m : ℝ}
  (hm : 0 < m) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (N : ℕ) :
  Filter.Tendsto (fun ℓ => ℓ ^ 3 * PhyslibColdAtoms.DiluteGas.boxGround m S N ℓ) Filter.atTop
    (nhds (PhyslibColdAtoms.DiluteGas.pairCoupling m S / 2 * (↑N * (↑N - 1))))
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
