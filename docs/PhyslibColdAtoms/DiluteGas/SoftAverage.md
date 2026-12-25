# The average of the soft potential over a cube

Module `PhyslibColdAtoms.DiluteGas.SoftAverage`, source [`PhyslibColdAtoms/DiluteGas/SoftAverage.lean`](../../../PhyslibColdAtoms/DiluteGas/SoftAverage.lean).

## Overview

Dyson's lemma leaves a soft potential between each atom and its nearest neighbour. Here its average
over independent atoms, spread evenly over a cube of side `ℓ`, is bounded from below: up to effects of
the walls and of a third atom nearby, it is `4π/ℓ³` for each ordered pair.

## Key results

* `isSoft_shell` : the weight that is constant between the range of the potential and a radius `R`.
* `softAt_ge` : the nearest neighbour is the only one unless a third atom is within `R`.
* `integral_soft_ge` : `⟨∑ᵢ w(nearest)⟩ ≥ N(N-1) (4π/ℓ³) ((1 - 2R/ℓ)³ - (N-2)(4π/3)(R/ℓ)³)`.

## A. The weight

### `PhyslibColdAtoms.DiluteGas.shell`

The constant weight between the radii `R₀` and `R`, with `∫ r² w dr = 1`.

```lean
def PhyslibColdAtoms.DiluteGas.shell (R₀ R r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def shell (R₀ R r : ℝ) : ℝ := (Set.Ioo R₀ R).indicator (fun _ => 3 / (R ^ 3 - R₀ ^ 3)) r
```

### `PhyslibColdAtoms.DiluteGas.cube_sub_pos`

```lean
theorem PhyslibColdAtoms.DiluteGas.cube_sub_pos {R₀ R : ℝ} (h0 : 0 ≤ R₀) (h : R₀ < R) : 0 < R ^ 3 - R₀ ^ 3
```

Hypotheses:

- `h0 : 0 ≤ R₀`
- `h : R₀ < R`

### `PhyslibColdAtoms.DiluteGas.measurable_shell`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_shell {R₀ R : ℝ} :
  Measurable (PhyslibColdAtoms.DiluteGas.shell R₀ R)
```

### `PhyslibColdAtoms.DiluteGas.shell_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.shell_nonneg {R₀ R : ℝ} (h0 : 0 ≤ R₀) (h : R₀ < R) (r : ℝ) :
  0 ≤ PhyslibColdAtoms.DiluteGas.shell R₀ R r
```

Hypotheses:

- `h0 : 0 ≤ R₀`
- `h : R₀ < R`

### `PhyslibColdAtoms.DiluteGas.shell_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.shell_le {R₀ R : ℝ} (h0 : 0 ≤ R₀) (h : R₀ < R) (r : ℝ) :
  PhyslibColdAtoms.DiluteGas.shell R₀ R r ≤ 3 / (R ^ 3 - R₀ ^ 3)
```

Hypotheses:

- `h0 : 0 ≤ R₀`
- `h : R₀ < R`

### `PhyslibColdAtoms.DiluteGas.shell_eq_zero`

```lean
theorem PhyslibColdAtoms.DiluteGas.shell_eq_zero {R₀ R r : ℝ} (h : R ≤ r) :
  PhyslibColdAtoms.DiluteGas.shell R₀ R r = 0
```

Hypotheses:

- `h : R ≤ r`

### `PhyslibColdAtoms.DiluteGas.lintegral_shell`

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_shell {R₀ R : ℝ} (h0 : 0 ≤ R₀) (h : R₀ < R) :
  ∫⁻ (r : ℝ) in Set.Ioi 0, ENNReal.ofReal (r ^ 2 * PhyslibColdAtoms.DiluteGas.shell R₀ R r) = 1
```

Hypotheses:

- `h0 : 0 ≤ R₀`
- `h : R₀ < R`

### `PhyslibColdAtoms.DiluteGas.isSoft_shell`

The constant weight may stand for the strong potential.

```lean
theorem PhyslibColdAtoms.DiluteGas.isSoft_shell {R : ℝ} (S : PhyslibColdAtoms.Scattering.ShortRange)
  (h : S.range < R) :
  PhyslibColdAtoms.DiluteGas.IsSoft S (PhyslibColdAtoms.DiluteGas.shell S.range R)
    (3 / (R ^ 3 - S.range ^ 3))
```

Hypotheses:

- `h : S.range < R`

## B. Integrals over space

### `PhyslibColdAtoms.DiluteGas.lintegral_eucl`

`∫ g(|x|) d³x = 4π ∫ r² g(r) dr`.

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_eucl {g : ℝ → ℝ} (hg : Measurable g) :
  ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      ENNReal.ofReal (g (PhyslibColdAtoms.DiluteGas.eucl x)) =
    ENNReal.ofReal (4 * Real.pi) * ∫⁻ (r : ℝ) in Set.Ioi 0, ENNReal.ofReal (r ^ 2 * g r)
```

Hypotheses:

- `hg : Measurable g`

### `PhyslibColdAtoms.DiluteGas.volume_eucl_lt`

The volume of a ball.

```lean
theorem PhyslibColdAtoms.DiluteGas.volume_eucl_lt {R : ℝ} (hR : 0 ≤ R)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  MeasureTheory.volume {y | PhyslibColdAtoms.DiluteGas.eucl (x - y) < R} =
    ENNReal.ofReal (4 / 3 * Real.pi * R ^ 3)
```

Hypotheses:

- `hR : 0 ≤ R`

## C. Averages over the cube

### `PhyslibColdAtoms.DiluteGas.cubeUnif_eq`

```lean
theorem PhyslibColdAtoms.DiluteGas.cubeUnif_eq {ℓ : ℝ} (hℓ : 0 < ℓ) :
  PhyslibColdAtoms.DiluteGas.cubeUnif ℓ =
    (ENNReal.ofReal (ℓ ^ 3))⁻¹ • MeasureTheory.volume.restrict (PhyslibColdAtoms.DiluteGas.cube ℓ)
```

Hypotheses:

- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.DiluteGas.lintegral_cubeUnif`

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_cubeUnif {ℓ : ℝ} (hℓ : 0 < ℓ)
  (F : PhyslibColdAtoms.ManyAtoms.Pos 3 → ENNReal) :
  ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), F x ∂PhyslibColdAtoms.DiluteGas.cubeUnif ℓ =
    (ENNReal.ofReal (ℓ ^ 3))⁻¹ *
      ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, F x
```

Hypotheses:

- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.DiluteGas.cubeUnif_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.cubeUnif_le {ℓ : ℝ} (hℓ : 0 < ℓ)
  (F : PhyslibColdAtoms.ManyAtoms.Pos 3 → ENNReal) :
  ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), F x ∂PhyslibColdAtoms.DiluteGas.cubeUnif ℓ ≤
    (ENNReal.ofReal (ℓ ^ 3))⁻¹ * ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), F x
```

Hypotheses:

- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.DiluteGas.lintegral_pair_ge`

**Two atoms**: the average of `w(xᵢ - xⱼ)` is at least `4π/ℓ³` times the share of the cube that is
farther than `R` from the walls.

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_pair_ge.{u_1} {R₀ R ℓ : ℝ} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (h0 : 0 ≤ R₀) (h : R₀ < R) (hℓ : 2 * R ≤ ℓ) {i j : ι} (hij : i ≠ j) :
  ENNReal.ofReal (4 * Real.pi / ℓ ^ 3 * (1 - 2 * R / ℓ) ^ 3) ≤
    ∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ENNReal.ofReal
        (PhyslibColdAtoms.DiluteGas.shell R₀ R
          (PhyslibColdAtoms.DiluteGas.eucl
            (X i - X j))) ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ
```

Hypotheses:

- `h0 : 0 ≤ R₀`
- `h : R₀ < R`
- `hℓ : 2 * R ≤ ℓ`
- `hij : i ≠ j`

### `PhyslibColdAtoms.DiluteGas.lintegral_triple_le`

**Three atoms**: both `j` and `k` close to `i`.

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_triple_le.{u_1} {R₀ R ℓ : ℝ} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] (h0 : 0 ≤ R₀) (h : R₀ < R) (hℓ : 0 < ℓ) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
  (hjk : j ≠ k) :
  (∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ENNReal.ofReal
          (PhyslibColdAtoms.DiluteGas.shell R₀ R (PhyslibColdAtoms.DiluteGas.eucl (X i - X j))) *
        {y | PhyslibColdAtoms.DiluteGas.eucl (X i - y) < R}.indicator 1
          (X k) ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ) ≤
    ENNReal.ofReal (4 * Real.pi / ℓ ^ 3 * (4 / 3 * Real.pi * (R / ℓ) ^ 3))
```

Hypotheses:

- `h0 : 0 ≤ R₀`
- `h : R₀ < R`
- `hℓ : 0 < ℓ`
- `hij : i ≠ j`
- `hik : i ≠ k`
- `hjk : j ≠ k`

## D. The nearest neighbour

### `PhyslibColdAtoms.DiluteGas.nearest_le`

The soft potential from the nearest atom is at most its largest value.

```lean
theorem PhyslibColdAtoms.DiluteGas.nearest_le.{u_1} {ι : Type u_1} [DecidableEq ι] {w : ℝ → ℝ} {b : ℝ}
  (hb : 0 ≤ b) (hw : ∀ (r : ℝ), w r ≤ b) (J : Finset ι) (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : PhyslibColdAtoms.DiluteGas.nearest w J y x ≤ b
```

Hypotheses:

- `hb : 0 ≤ b`
- `hw : ∀ (r : ℝ), w r ≤ b`

### `PhyslibColdAtoms.DiluteGas.nearest_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.nearest_nonneg.{u_1} {ι : Type u_1} [DecidableEq ι] {w : ℝ → ℝ}
  (hw : ∀ (r : ℝ), 0 ≤ w r) (J : Finset ι) (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : 0 ≤ PhyslibColdAtoms.DiluteGas.nearest w J y x
```

Hypotheses:

- `hw : ∀ (r : ℝ), 0 ≤ w r`

### `PhyslibColdAtoms.DiluteGas.softAt_ge`

Every atom within `R` counts, unless a third one is within `R` as well.

```lean
theorem PhyslibColdAtoms.DiluteGas.softAt_ge.{u_1} {R₀ R : ℝ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (h0 : 0 ≤ R₀) (h : R₀ < R) (i : ι) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  ∑ j ∈ Finset.univ.erase i,
      (PhyslibColdAtoms.DiluteGas.shell R₀ R (PhyslibColdAtoms.DiluteGas.eucl (X i - X j)) -
        ∑ k ∈ (Finset.univ.erase i).erase j,
          PhyslibColdAtoms.DiluteGas.shell R₀ R (PhyslibColdAtoms.DiluteGas.eucl (X i - X j)) *
            {y | PhyslibColdAtoms.DiluteGas.eucl (X i - y) < R}.indicator 1 (X k)) ≤
    PhyslibColdAtoms.DiluteGas.softAt (PhyslibColdAtoms.DiluteGas.shell R₀ R) i X
```

Hypotheses:

- `h0 : 0 ≤ R₀`
- `h : R₀ < R`

### `PhyslibColdAtoms.DiluteGas.integral_soft_ge`

**The average of the soft potential** of independent atoms in a cube.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_soft_ge.{u_1} {R₀ R : ℝ} {ι : Type u_1} [Fintype ι]
  [DecidableEq ι] {ℓ : ℝ} (h0 : 0 ≤ R₀) (h : R₀ < R) (hℓ : 2 * R ≤ ℓ) :
  ↑(Fintype.card ι) * (↑(Fintype.card ι) - 1) * (4 * Real.pi / ℓ ^ 3) *
      ((1 - 2 * R / ℓ) ^ 3 - (↑(Fintype.card ι) - 2) * (4 / 3 * Real.pi * (R / ℓ) ^ 3)) ≤
    ∫ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3),
      ∑ i,
        PhyslibColdAtoms.DiluteGas.softAt (PhyslibColdAtoms.DiluteGas.shell R₀ R) i
          X ∂MeasureTheory.Measure.pi fun x => PhyslibColdAtoms.DiluteGas.cubeUnif ℓ
```

Hypotheses:

- `h0 : 0 ≤ R₀`
- `h : R₀ < R`
- `hℓ : 2 * R ≤ ℓ`
