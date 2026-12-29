# A wave of a whole gas with the energy of the coupling `4πħ²a/m`

Module `PhyslibColdAtoms.DiluteGas.GasTrial`, source [`PhyslibColdAtoms/DiluteGas/GasTrial.lean`](../../../PhyslibColdAtoms/DiluteGas/GasTrial.lean).

## Overview

`N` atoms in a cube of side `L`, in the product wave

  `Ψ(x₁, …, x_N) = ∏ᵢ χ(xᵢ) ∏_{pairs} f(|xᵢ - xⱼ|)`,

with the wave `f` of `PairTrial` for each pair, and a wave `0 ≤ χ ≤ 1` of one atom that may vanish at the
walls. For a large gas the norm of `Ψ` is a very small number, so it is not enough to bound the energy and
the norm one after the other. Their quotient is bounded here, for any number of atoms.

## Idea

What atom `i` adds to the energy is at most a function of `xᵢ`, times the square of the wave `Ψᵢ` of the
other atoms alone. The atom itself has almost the whole cube to move in: whatever the others do, they take
at most the volume `(N-1) K₃` from it, with `K₃` the volume in which `f ≠ 1`. So

  `∫ h(xᵢ) |Ψᵢ|² ≤ (∫ h) / (∫ χ² - N K₃) ∫ |Ψ|²`,

and the norm drops out. This is how Dyson (1957) treats a gas of hard spheres.

## Key results

* `groupWave` : the wave of some of the atoms; `groupWave_insert` adds an atom.
* `remove_atom` : **the inequality above.**
* `gasWave_energy_le` : the energy of the product wave, for any number of atoms.

## References

* F. J. Dyson, Phys. Rev. 106, 20 (1957).
* E. H. Lieb, R. Seiringer, J. Yngvason, Phys. Rev. A 61, 043602 (2000).

## A. The wave of a group of atoms

### `PhyslibColdAtoms.DiluteGas.groupWave`

The wave of the atoms in `A` alone: `∏ χ(xᵢ)` over the atoms and `∏ f(xᵢ - xⱼ)` over the pairs.

```lean
def PhyslibColdAtoms.DiluteGas.groupWave.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) (η : ℝ) (χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ)
  (A : Finset ι) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def groupWave (S : ShortRange) (η : ℝ) (χ : Pos 3 → ℝ) (A : Finset ι) (X : ι → Pos 3) : ℝ :=
  (∏ i ∈ A, χ (X i)) * ∏ e ∈ A.sym2.filter (fun e => ¬ e.IsDiag), pairFactor S η X e
```

### `PhyslibColdAtoms.DiluteGas.groupWave_insert`

One more atom.

```lean
theorem PhyslibColdAtoms.DiluteGas.groupWave_insert.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {A : Finset ι} {i : ι} (hi : i ∉ A) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.groupWave S η χ (insert i A) X =
    (χ (X i) *
        ∏ j ∈ A,
          PhyslibColdAtoms.DiluteGas.pairTrial S η (PhyslibColdAtoms.DiluteGas.eucl (X i - X j))) *
      PhyslibColdAtoms.DiluteGas.groupWave S η χ A X
```

Hypotheses:

- `hi : i ∉ A`

### `PhyslibColdAtoms.DiluteGas.groupWave_update`

The wave of a group does not depend on the position of any other atom.

```lean
theorem PhyslibColdAtoms.DiluteGas.groupWave_update.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {A : Finset ι} {i : ι} (hi : i ∉ A) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3)
  (y : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.groupWave S η χ A (Function.update X i y) =
    PhyslibColdAtoms.DiluteGas.groupWave S η χ A X
```

Hypotheses:

- `hi : i ∉ A`

### `PhyslibColdAtoms.DiluteGas.groupWave_insert_update`

With an atom of the group at `y`.

```lean
theorem PhyslibColdAtoms.DiluteGas.groupWave_insert_update.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {A : Finset ι} {i : ι} (hi : i ∉ A) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3)
  (y : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.groupWave S η χ (insert i A) (Function.update X i y) =
    (χ y *
        ∏ j ∈ A,
          PhyslibColdAtoms.DiluteGas.pairTrial S η (PhyslibColdAtoms.DiluteGas.eucl (y - X j))) *
      PhyslibColdAtoms.DiluteGas.groupWave S η χ A X
```

Hypotheses:

- `hi : i ∉ A`

### `PhyslibColdAtoms.DiluteGas.groupWave_empty`

```lean
theorem PhyslibColdAtoms.DiluteGas.groupWave_empty.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : PhyslibColdAtoms.DiluteGas.groupWave S η χ ∅ X = 1
```

### `PhyslibColdAtoms.DiluteGas.groupWave_univ`

```lean
theorem PhyslibColdAtoms.DiluteGas.groupWave_univ.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  [Fintype ι] (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.groupWave S η χ Finset.univ X =
    (∏ i, χ (X i)) * PhyslibColdAtoms.DiluteGas.jastrow S η X
```

### `PhyslibColdAtoms.DiluteGas.measurable_groupWave`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_groupWave.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hχ : Measurable χ) (A : Finset ι) : Measurable (PhyslibColdAtoms.DiluteGas.groupWave S η χ A)
```

Hypotheses:

- `hχ : Measurable χ`

### `PhyslibColdAtoms.DiluteGas.others_mem`

The factor of one atom in the field of others.

```lean
theorem PhyslibColdAtoms.DiluteGas.others_mem.{u_1} {ι : Type u_1}
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} (hη : 0 < η) (hη4 : 4 * η < 1) (A : Finset ι)
  (Y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  0 ≤
      ∏ j ∈ A,
        PhyslibColdAtoms.DiluteGas.pairTrial S η (PhyslibColdAtoms.DiluteGas.eucl (x - Y j)) ∧
    ∏ j ∈ A, PhyslibColdAtoms.DiluteGas.pairTrial S η (PhyslibColdAtoms.DiluteGas.eucl (x - Y j)) ≤
      1
```

Hypotheses:

- `hη : 0 < η`
- `hη4 : 4 * η < 1`

### `PhyslibColdAtoms.DiluteGas.prodWeight_mem`

```lean
theorem PhyslibColdAtoms.DiluteGas.prodWeight_mem.{u_1} {ι : Type u_1}
  {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1) (A : Finset ι)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : 0 ≤ ∏ i ∈ A, χ (X i) ∧ ∏ i ∈ A, χ (X i) ≤ 1
```

Hypotheses:

- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1`

## B. The room that is left for one atom

### `PhyslibColdAtoms.DiluteGas.pairVolume`

The volume in which the wave of a pair differs from one, or slightly more.

```lean
def PhyslibColdAtoms.DiluteGas.pairVolume (S : PhyslibColdAtoms.Scattering.ShortRange) (η : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairVolume (S : ShortRange) (η : ℝ) : ℝ := 4 / 3 * Real.pi * (trialRange S η + 1) ^ 3
```

### `PhyslibColdAtoms.DiluteGas.pairVolume_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.pairVolume_nonneg (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} :
  0 ≤ PhyslibColdAtoms.DiluteGas.pairVolume S η
```

### `PhyslibColdAtoms.DiluteGas.room_le`

Whatever the atoms of `A` do, they take at most the volume `pairVolume` each from another atom.

```lean
theorem PhyslibColdAtoms.DiluteGas.room_le.{u_1} {ι : Type u_1} (S : PhyslibColdAtoms.Scattering.ShortRange)
  {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  (hη : 0 < η) (hη4 : 4 * η < 1) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1)
  {Λ : Set (PhyslibColdAtoms.ManyAtoms.Pos 3)}
  (hχ : MeasureTheory.IntegrableOn (fun x => χ x ^ 2) Λ MeasureTheory.volume) (A : Finset ι)
  (Y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  ENNReal.ofReal
      ((∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in Λ, χ x ^ 2) -
        ↑A.card * PhyslibColdAtoms.DiluteGas.pairVolume S η) ≤
    ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in Λ,
      ENNReal.ofReal
        ((χ x *
            ∏ j ∈ A,
              PhyslibColdAtoms.DiluteGas.pairTrial S η
                (PhyslibColdAtoms.DiluteGas.eucl (x - Y j))) ^
          2)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1`
- `hχ : MeasureTheory.IntegrableOn (fun x => χ x ^ 2) Λ MeasureTheory.volume`

### `PhyslibColdAtoms.DiluteGas.volume_cube`

```lean
theorem PhyslibColdAtoms.DiluteGas.volume_cube (ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
  MeasureTheory.volume (PhyslibColdAtoms.DiluteGas.cube ℓ) = ENNReal.ofReal (ℓ ^ 3)
```

Hypotheses:

- `hℓ : 0 ≤ ℓ`

### `PhyslibColdAtoms.DiluteGas.boxVolume`

The positions of all atoms in the cube, as a measure.

```lean
abbrev PhyslibColdAtoms.DiluteGas.boxVolume.{u_2} (ι : Type u_2) [Fintype ι] (ℓ : ℝ) :
  MeasureTheory.Measure (ι → PhyslibColdAtoms.ManyAtoms.Pos 3)
```

Definition:

```lean
noncomputable abbrev boxVolume (ι : Type*) [Fintype ι] (ℓ : ℝ) : Measure (ι → Pos 3) :=
  Measure.pi fun _ : ι => volume.restrict (cube ℓ)
```

### `PhyslibColdAtoms.DiluteGas.boxVolume_eq`

```lean
theorem PhyslibColdAtoms.DiluteGas.boxVolume_eq.{u_2} (ι : Type u_2) [Fintype ι] (ℓ : ℝ) :
  PhyslibColdAtoms.DiluteGas.boxVolume ι ℓ =
    MeasureTheory.volume.restrict (PhyslibColdAtoms.DiluteGas.boxes ι ℓ)
```

### `PhyslibColdAtoms.DiluteGas.remove_atom`

**One atom is taken out of the wave.** A function `H` of the position of atom `i`, weighted with the
wave of the others, costs at most `K'/J` of the norm, where `K'` is its integral and `J` the room that the
others leave for the atom. All atoms are in `Λ`, which may be the whole space.

```lean
theorem PhyslibColdAtoms.DiluteGas.remove_atom.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1)
  (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1) [Fintype ι]
  {Λ : Set (PhyslibColdAtoms.ManyAtoms.Pos 3)} (hχ : Continuous χ)
  (hχi : MeasureTheory.IntegrableOn (fun x => χ x ^ 2) Λ MeasureTheory.volume) {A : Finset ι}
  {i : ι} (hi : i ∉ A) {J K' : ℝ} (hJ : 0 < J)
  (hJA :
    J ≤
      (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in Λ, χ x ^ 2) -
        ↑A.card * PhyslibColdAtoms.DiluteGas.pairVolume S η)
  (hK' : 0 ≤ K') {F H : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ENNReal} (hF : Measurable F)
  (hH : Measurable H)
  (hFi :
    ∀ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (y : PhyslibColdAtoms.ManyAtoms.Pos 3),
      F (Function.update X i y) = F X)
  (hHi :
    ∀ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in Λ, H (Function.update X i x) ≤
        ENNReal.ofReal K') :
  (∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      H X *
        (F X *
          ENNReal.ofReal
            (PhyslibColdAtoms.DiluteGas.groupWave S η χ A X ^
              2)) ∂MeasureTheory.Measure.pi fun x => MeasureTheory.volume.restrict Λ) ≤
    ENNReal.ofReal (K' / J) *
      ∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
        F X *
          ENNReal.ofReal
            (PhyslibColdAtoms.DiluteGas.groupWave S η χ (insert i A) X ^
              2) ∂MeasureTheory.Measure.pi fun x => MeasureTheory.volume.restrict Λ
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1`
- `hχ : Continuous χ`
- `hχi : MeasureTheory.IntegrableOn (fun x => χ x ^ 2) Λ MeasureTheory.volume`
- `hi : i ∉ A`
- `hJ : 0 < J`
- `hJA : J ≤ (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in Λ, χ x ^ 2) - ↑A.card * PhyslibColdAtoms.DiluteGas.pairVolume S η`
- `hK' : 0 ≤ K'`
- `hF : Measurable F`
- `hH : Measurable H`
- `hFi : ∀ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (y : PhyslibColdAtoms.ManyAtoms.Pos 3), F (Function.update X i y) = F X`
- `hHi : ∀ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3), ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in Λ, H (Function.update X i x) ≤ ENNReal.ofReal K'`

## C. The gradient of a product

### `PhyslibColdAtoms.DiluteGas.partialD_ofReal`

```lean
theorem PhyslibColdAtoms.DiluteGas.partialD_ofReal {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {x : PhyslibColdAtoms.ManyAtoms.Pos 3} (hw : DifferentiableAt ℝ w x) (a : Fin 3) :
  PhyslibColdAtoms.ManyAtoms.partialD a (fun y => ↑(w y)) x = ↑((fderiv ℝ w x) (Pi.single a 1))
```

Hypotheses:

- `hw : DifferentiableAt ℝ w x`

### `PhyslibColdAtoms.DiluteGas.continuous_gradSq_ofReal`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_gradSq_ofReal {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : ContDiff ℝ 1 w) : Continuous (PhyslibColdAtoms.ManyAtoms.gradSq fun y => ↑(w y))
```

Hypotheses:

- `hw : ContDiff ℝ 1 w`

### `PhyslibColdAtoms.DiluteGas.gradSq_mul_le`

The gradient of `χ v g`, with the two terms of the product rule parted at the price `δ`.

```lean
theorem PhyslibColdAtoms.DiluteGas.gradSq_mul_le {u v : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  {x : PhyslibColdAtoms.ManyAtoms.Pos 3} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
  (hu2 : u x ^ 2 ≤ 1) (hv2 : v x ^ 2 ≤ 1) (g : ℝ) {«δ» : ℝ} (hδ : 0 < «δ») :
  PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(u y * v y * g)) x ≤
    g ^ 2 *
      ((1 + «δ»⁻¹) * PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(u y)) x +
        (1 + «δ») * PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(v y)) x)
```

Hypotheses:

- `hu : DifferentiableAt ℝ u x`
- `hv : DifferentiableAt ℝ v x`
- `hu2 : u x ^ 2 ≤ 1`
- `hv2 : v x ^ 2 ≤ 1`
- `hδ : 0 < «δ»`

## D. The energy of the whole gas

### `PhyslibColdAtoms.DiluteGas.gasWave`

**The wave of the gas**: `∏ᵢ χ(xᵢ) ∏_{pairs} f(|xᵢ - xⱼ|)`.

```lean
def PhyslibColdAtoms.DiluteGas.gasWave.{u_1} {ι : Type u_1} [DecidableEq ι] [Fintype ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) (η : ℝ) (χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : ℂ
```

Definition:

```lean
noncomputable def gasWave (S : ShortRange) (η : ℝ) (χ : Pos 3 → ℝ) (X : ι → Pos 3) : ℂ :=
  ((∏ i, χ (X i)) * jastrow S η X : ℝ)
```

### `PhyslibColdAtoms.DiluteGas.gasWave_eq`

```lean
theorem PhyslibColdAtoms.DiluteGas.gasWave_eq.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  [Fintype ι] (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.gasWave S η χ X =
    ↑(PhyslibColdAtoms.DiluteGas.groupWave S η χ Finset.univ X)
```

### `PhyslibColdAtoms.DiluteGas.gasWave_symm`

Exchanging atoms changes nothing.

```lean
theorem PhyslibColdAtoms.DiluteGas.gasWave_symm.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  [Fintype ι] (σ : Equiv.Perm ι) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.gasWave S η χ (X ∘ ⇑σ) = PhyslibColdAtoms.DiluteGas.gasWave S η χ X
```

### `PhyslibColdAtoms.DiluteGas.isWave_gasWave`

```lean
theorem PhyslibColdAtoms.DiluteGas.isWave_gasWave.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  [Fintype ι] (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1)
  (hχ : ContDiff ℝ 1 χ) :
  PhyslibColdAtoms.DiluteGas.IsWave S (PhyslibColdAtoms.DiluteGas.gasWave S η χ)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hχ : ContDiff ℝ 1 χ`

### `PhyslibColdAtoms.DiluteGas.pairDensity`

The energy density of a pair, `|f'|² + U f²`.

```lean
def PhyslibColdAtoms.DiluteGas.pairDensity (S : PhyslibColdAtoms.Scattering.ShortRange) (η r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def pairDensity (S : ShortRange) (η r : ℝ) : ℝ :=
  pairTrialSlope S η r ^ 2 + S.U r * pairTrial S η r ^ 2
```

### `PhyslibColdAtoms.DiluteGas.atomDensity_gasWave_le`

**The energy density of one atom** is a function of its position, times the square of the wave of the
other atoms alone.

```lean
theorem PhyslibColdAtoms.DiluteGas.atomDensity_gasWave_le.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  [Fintype ι] (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1)
  (hχ : ContDiff ℝ 1 χ) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1) {«δ» : ℝ} (hδ : 0 < «δ») (i : ι)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.atomDensity S (PhyslibColdAtoms.DiluteGas.gasWave S η χ) i X ≤
    PhyslibColdAtoms.DiluteGas.groupWave S η χ (Finset.univ.erase i) X ^ 2 *
      ((1 + «δ»⁻¹) * PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(χ y)) (X i) +
        (1 + «δ») *
          (∑ j ∈ Finset.univ.erase i,
              PhyslibColdAtoms.DiluteGas.pairDensity S η
                (PhyslibColdAtoms.DiluteGas.eucl (X i - X j)) +
            ∑ j ∈ Finset.univ.erase i,
              ∑ k ∈ (Finset.univ.erase i).erase j,
                |PhyslibColdAtoms.DiluteGas.pairTrialSlope S η
                      (PhyslibColdAtoms.DiluteGas.eucl (X i - X j))| *
                  |PhyslibColdAtoms.DiluteGas.pairTrialSlope S η
                      (PhyslibColdAtoms.DiluteGas.eucl (X i - X k))|))
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hχ : ContDiff ℝ 1 χ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1`
- `hδ : 0 < «δ»`

### `PhyslibColdAtoms.DiluteGas.gasPrice`

The energy per atom of the gas wave in units of `ħ²/2m`, for `N` atoms with the room `J`. The first
term is the price `D` of the walls, the second the pairs, the third three atoms close together.

```lean
def PhyslibColdAtoms.DiluteGas.gasPrice (S : PhyslibColdAtoms.Scattering.ShortRange) (η «δ» D J N : ℝ) :
  ℝ
```

Definition:

```lean
noncomputable def gasPrice (S : ShortRange) (η δ D J N : ℝ) : ℝ :=
  (1 + δ⁻¹) * (D / J) + (1 + δ) * (N * (4 * Real.pi * ((1 / (1 - 4 * η)) ^ 2 * S.scatteringLength) / J) +
    N ^ 2 * (slopeMass S η / J) ^ 2)
```

### `PhyslibColdAtoms.DiluteGas.lintegral_atomDensity_le`

One atom, integrated over the positions of all.

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_atomDensity_le.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  [Fintype ι] (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1)
  (hχ : ContDiff ℝ 1 χ) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1) {ℓ «δ» J : ℝ} (hδ : 0 < «δ») (hJ : 0 < J)
  (hJN :
    J ≤
      (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, χ x ^ 2) -
        ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η)
  (i : ι) :
  ∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ENNReal.ofReal
        (PhyslibColdAtoms.DiluteGas.atomDensity S (PhyslibColdAtoms.DiluteGas.gasWave S η χ) i
          X) ∂PhyslibColdAtoms.DiluteGas.boxVolume ι ℓ ≤
    ENNReal.ofReal
        (PhyslibColdAtoms.DiluteGas.gasPrice S η «δ»
          (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ,
            PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(χ y)) x)
          J ↑(Fintype.card ι)) *
      ∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
        ENNReal.ofReal
          (PhyslibColdAtoms.DiluteGas.groupWave S η χ Finset.univ X ^
            2) ∂PhyslibColdAtoms.DiluteGas.boxVolume ι ℓ
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hχ : ContDiff ℝ 1 χ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1`
- `hδ : 0 < «δ»`
- `hJ : 0 < J`
- `hJN : J ≤ (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, χ x ^ 2) - ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η`

### `PhyslibColdAtoms.DiluteGas.gasWave_norm_pos`

The wave of a gas that has room in the cube is not zero.

```lean
theorem PhyslibColdAtoms.DiluteGas.gasWave_norm_pos.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  [Fintype ι] (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1)
  (hχ : ContDiff ℝ 1 χ) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1) {ℓ J : ℝ} (hJ : 0 < J)
  (hJN :
    J ≤
      (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, χ x ^ 2) -
        ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η)
  (hℓ : 0 < ℓ) :
  0 <
    ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes ι ℓ,
      ‖PhyslibColdAtoms.DiluteGas.gasWave S η χ X‖ ^ 2
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hχ : ContDiff ℝ 1 χ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1`
- `hJ : 0 < J`
- `hJN : J ≤ (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, χ x ^ 2) - ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η`
- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.DiluteGas.gasWave_energy_le`

**The energy of the wave of the gas**, for any number `N` of atoms that leave room in the cube: at most
`N` times `gasPrice`, in units of `ħ²/2m`, times its norm.

```lean
theorem PhyslibColdAtoms.DiluteGas.gasWave_energy_le.{u_1} {ι : Type u_1} [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) {η : ℝ} {χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  [Fintype ι] (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) (hη : 0 < η) (hη4 : 4 * η < 1)
  (hχ : ContDiff ℝ 1 χ) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x)
  (h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1) {ℓ m «δ» J : ℝ} (hm : 0 < m)
  (hδ : 0 < «δ») (hJ : 0 < J)
  (hJN :
    J ≤
      (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, χ x ^ 2) -
        ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η) :
  PhyslibColdAtoms.DiluteGas.boxEnergy m S ℓ (PhyslibColdAtoms.DiluteGas.gasWave S η χ) ≤
    ↑Constants.ℏ ^ 2 / (2 * m) *
        (↑(Fintype.card ι) *
          PhyslibColdAtoms.DiluteGas.gasPrice S η «δ»
            (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ,
              PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(χ y)) x)
            J ↑(Fintype.card ι)) *
      ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.boxes ι ℓ,
        ‖PhyslibColdAtoms.DiluteGas.gasWave S η χ X‖ ^ 2
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hη : 0 < η`
- `hη4 : 4 * η < 1`
- `hχ : ContDiff ℝ 1 χ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ χ x`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), χ x ≤ 1`
- `hm : 0 < m`
- `hδ : 0 < «δ»`
- `hJ : 0 < J`
- `hJN : J ≤ (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, χ x ^ 2) - ↑(Fintype.card ι) * PhyslibColdAtoms.DiluteGas.pairVolume S η`
