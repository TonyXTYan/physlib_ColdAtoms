# `N` atoms in a box: the energy is at least that of the coupling `4πħ²a/m`

Module `PhyslibColdAtoms.DiluteGas.BoxEnergy`, source [`PhyslibColdAtoms/DiluteGas/BoxEnergy.lean`](../../../PhyslibColdAtoms/DiluteGas/BoxEnergy.lean).

## Overview

`N` atoms of mass `m` in a cube of side `ℓ` repel each other by a potential of short range, of any
strength, or with a hard core. With `g = 4πħ²a/m`, where `a` is the scattering length of two atoms, their
energy is at least

  `(g/2) N(N-1)/ℓ³`

up to factors that tend to one for a large box. The statement holds for **every** wave of the `N` atoms,
with any correlations and any symmetry, and no condition at the walls. In perturbation theory with the
bare potential one would find `∫V d³x` in place of `g`, which can be much larger or infinite.

## Idea

A small share `ε` of the kinetic energy is kept. The rest, with the potential, is traded for the soft
potential of Dyson's lemma. That one is weak enough that the kept kinetic energy holds the wave nearly
constant, and then the energy is the average of the soft potential. Lieb and Yngvason use Temple's
inequality for the last step. Here it is done by hand, from `|Ψ|² ≥ (1-δ)|c|² - |Ψ-c|²/δ`.

## Key results

* `boxEnergy` : the energy of `N` atoms in the cube.
* `mean_energy_ge` : the bound for the averages over the cube.
* `boxEnergy_ge` : **the bound in physical units.**

## References

* E. H. Lieb, J. Yngvason, Phys. Rev. Lett. 80, 2504 (1998).

## A. Integrals over the cube

### `PhyslibColdAtoms.DiluteGas.boxes`

The positions of all atoms in the cube.

```lean
def PhyslibColdAtoms.DiluteGas.boxes.{u_2} (ι : Type u_2) (ℓ : ℝ) :
  Set (ι → PhyslibColdAtoms.ManyAtoms.Pos 3)
```

Definition:

```lean
def boxes (ι : Type*) (ℓ : ℝ) : Set (ι → Pos 3) := Set.univ.pi fun _ => cube ℓ
```

### `PhyslibColdAtoms.DiluteGas.isCompact_boxes`

```lean
theorem PhyslibColdAtoms.DiluteGas.isCompact_boxes.{u_1} {ι : Type u_1} {ℓ : ℝ} :
  IsCompact (PhyslibColdAtoms.DiluteGas.boxes ι ℓ)
```

### `PhyslibColdAtoms.DiluteGas.measurableSet_boxes`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurableSet_boxes.{u_1} {ι : Type u_1} [Fintype ι] {ℓ : ℝ} :
  MeasurableSet (PhyslibColdAtoms.DiluteGas.boxes ι ℓ)
```

### `PhyslibColdAtoms.DiluteGas.pi_cubeUnif_eq`

Averages over the cube are integrals over the volume, divided by it.

```lean
theorem PhyslibColdAtoms.DiluteGas.pi_cubeUnif_eq.{u_1} {ι : Type u_1} [Fintype ι] {ℓ : ℝ} (hℓ : 0 < ℓ) :
  (MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ) =
    (ENNReal.ofReal ((ℓ ^ 3) ^ Fintype.card ι))⁻¹ •
      MeasureTheory.volume.restrict (PhyslibColdAtoms.DiluteGas.boxes ι ℓ)
```

Hypotheses:

- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.DiluteGas.integral_mean`

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_mean.{u_1} {ι : Type u_1} [Fintype ι] {ℓ : ℝ} (hℓ : 0 < ℓ)
  (g : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℝ) :
  (∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      g X ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ) =
    ((ℓ ^ 3) ^ Fintype.card ι)⁻¹ *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes ι ℓ, g X
```

Hypotheses:

- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.DiluteGas.integrableOn_boxes`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrableOn_boxes.{u_1} {ι : Type u_1} [Fintype ι] {ℓ : ℝ}
  {g : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℝ} (hg : Continuous g) :
  MeasureTheory.IntegrableOn g (PhyslibColdAtoms.DiluteGas.boxes ι ℓ) MeasureTheory.volume
```

Hypotheses:

- `hg : Continuous g`

### `PhyslibColdAtoms.DiluteGas.integrableOn_repulsion`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrableOn_repulsion.{u_1} {ι : Type u_1} [Fintype ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ : ℝ}
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  (i j : ι) :
  MeasureTheory.IntegrableOn
    (fun X => S.U (PhyslibColdAtoms.DiluteGas.eucl (X i - X j)) * ‖Ψ X‖ ^ 2)
    (PhyslibColdAtoms.DiluteGas.boxes ι ℓ) MeasureTheory.volume
```

Hypotheses:

- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`

### `PhyslibColdAtoms.DiluteGas.integrableOn_atomDensity`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrableOn_atomDensity.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ : ℝ}
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  (i : ι) :
  MeasureTheory.IntegrableOn (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i)
    (PhyslibColdAtoms.DiluteGas.boxes ι ℓ) MeasureTheory.volume
```

Hypotheses:

- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`

### `PhyslibColdAtoms.DiluteGas.atomDensity_ge`

```lean
theorem PhyslibColdAtoms.DiluteGas.atomDensity_ge.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  (i : ι) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.gradAt i Ψ X ≤ PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`

### `PhyslibColdAtoms.DiluteGas.integrableOn_partDensity`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrableOn_partDensity.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ : ℝ}
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (R : ℝ) (i : ι) :
  MeasureTheory.IntegrableOn (PhyslibColdAtoms.DiluteGas.partDensity S d R Ψ i)
    (PhyslibColdAtoms.DiluteGas.boxes ι ℓ) MeasureTheory.volume
```

Hypotheses:

- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hd0 : 0 ≤ d`
- `hd1 : d ≤ 1`

### `PhyslibColdAtoms.DiluteGas.partDensity_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.partDensity_nonneg.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  {d : ℝ} (hd1 : d ≤ 1) (R : ℝ) (i : ι) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  0 ≤ PhyslibColdAtoms.DiluteGas.partDensity S d R Ψ i X
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hd1 : d ≤ 1`

### `PhyslibColdAtoms.DiluteGas.partDensity_ge`

A share `ε` of all kinetic energy and the rest near other atoms.

```lean
theorem PhyslibColdAtoms.DiluteGas.partDensity_ge.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  {d ε : ℝ} (hε : 0 ≤ ε) (hd : d ≤ 1 - ε) (R : ℝ) (i : ι)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  ε * PhyslibColdAtoms.DiluteGas.gradAt i Ψ X +
      (1 - ε) * PhyslibColdAtoms.DiluteGas.partDensity S 1 R Ψ i X ≤
    PhyslibColdAtoms.DiluteGas.partDensity S d R Ψ i X
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hε : 0 ≤ ε`
- `hd : d ≤ 1 - ε`

### `PhyslibColdAtoms.DiluteGas.dyson_many`

Dyson's lemma for all atoms, with integrals of real functions.

```lean
theorem PhyslibColdAtoms.DiluteGas.dyson_many.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ : ℝ} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {w : ℝ → ℝ} {b : ℝ} (hw : PhyslibColdAtoms.DiluteGas.IsSoft S w b)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  {R : ℝ} (hR : ∀ (r : ℝ), R ≤ r → w r = 0) :
  S.scatteringLength *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes ι ℓ,
        (∑ i, PhyslibColdAtoms.DiluteGas.softAt w i X) * ‖Ψ X‖ ^ 2 ≤
    ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes ι ℓ,
      ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S 1 R Ψ i X
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hw : PhyslibColdAtoms.DiluteGas.IsSoft S w b`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hR : ∀ (r : ℝ), R ≤ r → w r = 0`

## B. A weak potential and a gap

### `PhyslibColdAtoms.DiluteGas.norm_sq_ge`

For a wave that is nearly the constant `c`: `|z|² ≥ (1-δ)|c|² - |z-c|²/δ`.

```lean
theorem PhyslibColdAtoms.DiluteGas.norm_sq_ge (z c : ℂ) {«δ» : ℝ} (h0 : 0 < «δ») (h1 : «δ» ≤ 1) :
  (1 - «δ») * ‖c‖ ^ 2 - «δ»⁻¹ * ‖z - c‖ ^ 2 ≤ ‖z‖ ^ 2
```

Hypotheses:

- `h0 : 0 < «δ»`
- `h1 : «δ» ≤ 1`

### `PhyslibColdAtoms.DiluteGas.mean_energy_ge`

**The energy per volume of configuration space**, in units of `ħ²/2m`. A share `ε` of the kinetic
energy holds the wave together against the soft potential; `δ` is the price. The share
`d ≤ 1 - ε` of the kinetic energy farther than `R` from all other atoms is not needed.

```lean
theorem PhyslibColdAtoms.DiluteGas.mean_energy_ge.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ : ℝ} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  (hℓ : 0 < ℓ) {w : ℝ → ℝ} {b : ℝ} (hw : PhyslibColdAtoms.DiluteGas.IsSoft S w b)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {R : ℝ} (hR : ∀ (r : ℝ), R ≤ r → w r = 0) {d : ℝ} (hd0 : 0 ≤ d)
  (hd : d ≤ 1 - ε) (hδ : S.scatteringLength * (↑(Fintype.card ι) * b) * ℓ ^ 2 / ε ≤ 1) {M : ℝ}
  (hM :
    M ≤
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
        ∑ i,
          PhyslibColdAtoms.DiluteGas.softAt w i
            X ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ) :
  ((1 - ε) * (1 - S.scatteringLength * (↑(Fintype.card ι) * b) * ℓ ^ 2 / ε) *
        (S.scatteringLength * M) *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
        ‖Ψ X‖ ^ 2 ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ) ≤
    ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ∑ i,
        PhyslibColdAtoms.DiluteGas.partDensity S d R Ψ i
          X ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hℓ : 0 < ℓ`
- `hw : PhyslibColdAtoms.DiluteGas.IsSoft S w b`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hε : 0 < ε`
- `hε1 : ε ≤ 1`
- `hR : ∀ (r : ℝ), R ≤ r → w r = 0`
- `hd0 : 0 ≤ d`
- `hd : d ≤ 1 - ε`
- `hδ : S.scatteringLength * (↑(Fintype.card ι) * b) * ℓ ^ 2 / ε ≤ 1`
- `hM : M ≤ ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3), ∑ i, PhyslibColdAtoms.DiluteGas.softAt w i X ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ`

## C. In physical units

### `PhyslibColdAtoms.DiluteGas.boxEnergy`

The energy of `N` atoms of mass `m` in the cube of side `ℓ`:
`∑ᵢ (ħ²/2m) ∫|∇ᵢΨ|² + ½ ∑_{i≠j} ∫ V(xᵢ - xⱼ)|Ψ|²`, integrated over all positions in the cube.

```lean
def PhyslibColdAtoms.DiluteGas.boxEnergy.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (m : ℝ)
  (S : PhyslibColdAtoms.Scattering.ShortRange) (ℓ : ℝ)
  (Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ) : ℝ
```

Definition:

```lean
noncomputable def boxEnergy (m : ℝ) (S : ShortRange) (ℓ : ℝ) (Ψ : (ι → Pos 3) → ℂ) : ℝ :=
  ∑ i, ℏ ^ 2 / (2 * m) * (∫ X in boxes ι ℓ, gradAt i Ψ X) +
    1 / 2 * ∑ i, ∑ j ∈ univ.erase i, ∫ X in boxes ι ℓ, S.potential m (eucl (X i - X j)) * ‖Ψ X‖ ^ 2
```

### `PhyslibColdAtoms.DiluteGas.boxEnergy_eq`

```lean
theorem PhyslibColdAtoms.DiluteGas.boxEnergy_eq.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ : ℝ} (m : ℝ)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) :
  PhyslibColdAtoms.DiluteGas.boxEnergy m S ℓ Ψ =
    ↑Constants.ℏ ^ 2 / (2 * m) *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes ι ℓ,
        ∑ i, PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X
```

Hypotheses:

- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`

### `PhyslibColdAtoms.DiluteGas.pairCoupling`

The coupling `g = 4πħ²a/m` of two atoms, which is `∫ V ψ₀ d³x`
(`ShortRange.integral_potential_mul_pairWave`).

```lean
def PhyslibColdAtoms.DiluteGas.pairCoupling (m : ℝ) (S : PhyslibColdAtoms.Scattering.ShortRange) : ℝ
```

Definition:

```lean
noncomputable def pairCoupling (m : ℝ) (S : ShortRange) : ℝ := 4 * Real.pi * ℏ ^ 2 * S.scatteringLength / m
```

### `PhyslibColdAtoms.DiluteGas.lossFactor`

The factor by which the bound of `boxEnergy_ge` differs from the energy of the coupling `g`.

```lean
def PhyslibColdAtoms.DiluteGas.lossFactor (S : PhyslibColdAtoms.Scattering.ShortRange) (ℓ R ε n : ℝ) : ℝ
```

Definition:

```lean
noncomputable def lossFactor (S : ShortRange) (ℓ R ε n : ℝ) : ℝ :=
  (1 - ε) * (1 - 3 * S.scatteringLength * n * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3))) *
    ((1 - 2 * R / ℓ) ^ 3 - (n - 2) * (4 / 3 * Real.pi * (R / ℓ) ^ 3))
```

### `PhyslibColdAtoms.DiluteGas.boxDensity_ge`

The bound in units of `ħ²/2m`. A share `d` of the kinetic energy is left over where an atom is farther
than `R` from all others.

```lean
theorem PhyslibColdAtoms.DiluteGas.boxDensity_ge.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ : ℝ} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  {R : ℝ} (hR : S.range < R) (hℓ : 2 * R ≤ ℓ) {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
  (hδ : 3 * S.scatteringLength * ↑(Fintype.card ι) * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1)
  {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 - ε) :
  4 * Real.pi * S.scatteringLength / ℓ ^ 3 *
          PhyslibColdAtoms.DiluteGas.lossFactor S ℓ R ε ↑(Fintype.card ι) *
        (↑(Fintype.card ι) * (↑(Fintype.card ι) - 1)) *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes ι ℓ,
        ‖Ψ X‖ ^ 2 ≤
    ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes ι ℓ,
      ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S d R Ψ i X
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hR : S.range < R`
- `hℓ : 2 * R ≤ ℓ`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hε : 0 < ε`
- `hε1 : ε ≤ 1`
- `hδ : 3 * S.scatteringLength * ↑(Fintype.card ι) * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1`
- `hd0 : 0 ≤ d`
- `hd : d ≤ 1 - ε`

### `PhyslibColdAtoms.DiluteGas.boxEnergy_ge`

**`N` atoms in a box have at least the energy of the coupling `g = 4πħ²a/m`.** For a repulsive
potential of range `R₀`, of any strength and with or without a hard core, every wave `Ψ` of `N` atoms in
a cube of side `ℓ`, correlated in any way, has an energy of at least

  `(g/2) N(N-1)/ℓ³ · (1-ε) (1 - 3aNℓ²/(ε(R³-R₀³))) ((1-2R/ℓ)³ - (N-2)(4π/3)(R/ℓ)³)`

for every `0 < ε ≤ 1` and every length `R > R₀`.

```lean
theorem PhyslibColdAtoms.DiluteGas.boxEnergy_ge.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {ℓ m : ℝ} (hm : 0 < m)
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {R : ℝ} (hR : S.range < R) (hℓ : 2 * R ≤ ℓ)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
  (hδ : 3 * S.scatteringLength * ↑(Fintype.card ι) * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1) :
  PhyslibColdAtoms.DiluteGas.pairCoupling m S / 2 *
          (↑(Fintype.card ι) * (↑(Fintype.card ι) - 1) / ℓ ^ 3) *
        PhyslibColdAtoms.DiluteGas.lossFactor S ℓ R ε ↑(Fintype.card ι) *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes ι ℓ,
        ‖Ψ X‖ ^ 2 ≤
    PhyslibColdAtoms.DiluteGas.boxEnergy m S ℓ Ψ
```

Hypotheses:

- `hm : 0 < m`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hR : S.range < R`
- `hℓ : 2 * R ≤ ℓ`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hε : 0 < ε`
- `hε1 : ε ≤ 1`
- `hδ : 3 * S.scatteringLength * ↑(Fintype.card ι) * ℓ ^ 2 / (ε * (R ^ 3 - S.range ^ 3)) ≤ 1`

### `PhyslibColdAtoms.DiluteGas.tendsto_price`

The price `δ` of keeping the wave together is small in a large box when `R` is a fixed share of its
side.

```lean
theorem PhyslibColdAtoms.DiluteGas.tendsto_price (R₀ C : ℝ) {t : ℝ} (ht : 0 < t) :
  Filter.Tendsto (fun ℓ => C * ℓ ^ 2 / (t * ((t * ℓ) ^ 3 - R₀ ^ 3))) Filter.atTop (nhds 0)
```

Hypotheses:

- `ht : 0 < t`
