# Dyson's lemma for many atoms

Module `PhyslibColdAtoms.DiluteGas.DysonLemma`, source [`PhyslibColdAtoms/DiluteGas/DysonLemma.lean`](../../../PhyslibColdAtoms/DiluteGas/DysonLemma.lean).

## Overview

A strong repulsion of short range is traded for a weak one of longer range. For atoms at `x₁, …, x_N` in
a convex region the energy of every wave `Ψ`, however correlated, is at least that of a soft potential
between each atom and its nearest neighbour, whose strength is the scattering length `a`:

  `∑ᵢ (|∇ᵢΨ|² + ∑_{j≠i} U(xᵢ - xⱼ)|Ψ|²) ≥ a ∑ᵢ w(distance from i to its nearest neighbour) |Ψ|²`,

integrated over the positions of all atoms. Here `U = mV/ħ²`, and the weight `w ≥ 0` is anything that
vanishes within the range of `V` and has `∫ r² w dr ≤ 1`. The potential may be as strong as one likes, or
a hard core: only `a` is left of it.

## Idea

The region is divided into the cells of points that are nearest to one of the other atoms. A cell is
star-shaped about its atom, so the inequality for one ray applies along every ray from it.

## Key results

* `lintegral_polar` : an integral over space as one over directions and distances.
* `dyson_star` : one atom near another one, in a star-shaped region.
* `dyson_among` : one atom among many fixed ones.
* `share` : what is counted of the kinetic energy, less where all other atoms are far away.
* `dyson_atom` : one of `N` atoms, averaged over the positions of the others.

The sum over all atoms is `dyson_many` in `BoxEnergy`.

## A. Distances and directions

### `PhyslibColdAtoms.DiluteGas.eucl`

The distance from the origin, `√(x² + y² + z²)`.

```lean
def PhyslibColdAtoms.DiluteGas.eucl (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def eucl (x : Pos 3) : ℝ := ‖(WithLp.toLp 2 x : Space3)‖
```

### `PhyslibColdAtoms.DiluteGas.eucl_sq`

```lean
theorem PhyslibColdAtoms.DiluteGas.eucl_sq (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.eucl x ^ 2 = ∑ a, x a ^ 2
```

### `PhyslibColdAtoms.DiluteGas.eucl_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.eucl_nonneg (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  0 ≤ PhyslibColdAtoms.DiluteGas.eucl x
```

### `PhyslibColdAtoms.DiluteGas.continuous_eucl`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_eucl : Continuous PhyslibColdAtoms.DiluteGas.eucl
```

### `PhyslibColdAtoms.DiluteGas.eucl_smul`

```lean
theorem PhyslibColdAtoms.DiluteGas.eucl_smul (t : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.eucl (t • x) = |t| * PhyslibColdAtoms.DiluteGas.eucl x
```

### `PhyslibColdAtoms.DiluteGas.eucl_neg`

```lean
theorem PhyslibColdAtoms.DiluteGas.eucl_neg (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.eucl (-x) = PhyslibColdAtoms.DiluteGas.eucl x
```

### `PhyslibColdAtoms.DiluteGas.eucl_sub_comm`

```lean
theorem PhyslibColdAtoms.DiluteGas.eucl_sub_comm (x y : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.eucl (x - y) = PhyslibColdAtoms.DiluteGas.eucl (y - x)
```

### `PhyslibColdAtoms.DiluteGas.abs_apply_le_eucl`

```lean
theorem PhyslibColdAtoms.DiluteGas.abs_apply_le_eucl (x : PhyslibColdAtoms.ManyAtoms.Pos 3) (a : Fin 3) :
  |x a| ≤ PhyslibColdAtoms.DiluteGas.eucl x
```

### `PhyslibColdAtoms.DiluteGas.Dir`

A direction in space.

```lean
abbrev PhyslibColdAtoms.DiluteGas.Dir : Set PhyslibColdAtoms.Scattering.Space3
```

Definition:

```lean
noncomputable abbrev Dir := Metric.sphere (0 : Space3) 1
```

### `PhyslibColdAtoms.DiluteGas.unit`

The unit vector of a direction.

```lean
def PhyslibColdAtoms.DiluteGas.unit (n : ↑PhyslibColdAtoms.DiluteGas.Dir) :
  PhyslibColdAtoms.ManyAtoms.Pos 3
```

Definition:

```lean
noncomputable def unit (n : Dir) : Pos 3 := WithLp.ofLp (n : Space3)
```

### `PhyslibColdAtoms.DiluteGas.eucl_unit`

```lean
theorem PhyslibColdAtoms.DiluteGas.eucl_unit (n : ↑PhyslibColdAtoms.DiluteGas.Dir) :
  PhyslibColdAtoms.DiluteGas.eucl (PhyslibColdAtoms.DiluteGas.unit n) = 1
```

### `PhyslibColdAtoms.DiluteGas.continuous_unit`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_unit : Continuous PhyslibColdAtoms.DiluteGas.unit
```

### `PhyslibColdAtoms.DiluteGas.lintegral_polar`

**An integral over space** as an integral over the directions and the distances.

```lean
theorem PhyslibColdAtoms.DiluteGas.lintegral_polar {F : PhyslibColdAtoms.ManyAtoms.Pos 3 → ENNReal}
  (hF : Measurable F) :
  ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), F x =
    ∫⁻ (n : ↑PhyslibColdAtoms.DiluteGas.Dir),
      ∫⁻ (r : ℝ) in Set.Ioi 0,
        ENNReal.ofReal (r ^ 2) *
          F (r • PhyslibColdAtoms.DiluteGas.unit n) ∂MeasureTheory.volume.toSphere
```

Hypotheses:

- `hF : Measurable F`

## B. One atom near another

### `PhyslibColdAtoms.DiluteGas.IsSoft`

A weight that may stand for the strong potential `S`: not negative, zero within the range, bounded,
and with `∫ r² w dr ≤ 1`.

```lean
structure PhyslibColdAtoms.DiluteGas.IsSoft (S : PhyslibColdAtoms.Scattering.ShortRange) (w : ℝ → ℝ) (b : ℝ) :
  Prop
```

Definition:

```lean
structure IsSoft (S : ShortRange) (w : ℝ → ℝ) (b : ℝ) : Prop where
  meas : Measurable w
  nonneg : ∀ r, 0 ≤ w r
  le : ∀ r, w r ≤ b
  zero : ∀ r, r ≤ S.range → w r = 0
  mass : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * w r) ≤ 1
```

### `PhyslibColdAtoms.DiluteGas.norm_fderiv_unit_sq_le`

The slope of a wave along a ray is at most its gradient.

```lean
theorem PhyslibColdAtoms.DiluteGas.norm_fderiv_unit_sq_le (φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) (n : ↑PhyslibColdAtoms.DiluteGas.Dir) :
  ‖(fderiv ℝ φ x) (PhyslibColdAtoms.DiluteGas.unit n)‖ ^ 2 ≤ PhyslibColdAtoms.ManyAtoms.gradSq φ x
```

### `PhyslibColdAtoms.DiluteGas.measurable_gradSq`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_gradSq {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ}
  (hφ : ContDiff ℝ 1 φ) : Measurable (PhyslibColdAtoms.ManyAtoms.gradSq φ)
```

Hypotheses:

- `hφ : ContDiff ℝ 1 φ`

### `PhyslibColdAtoms.DiluteGas.dyson_star`

**Dyson's lemma in a star-shaped region** `B` about `y`: the energy of a wave near a repulsive centre
at `y` is at least `a ∫ w |φ|²`.

```lean
theorem PhyslibColdAtoms.DiluteGas.dyson_star {S : PhyslibColdAtoms.Scattering.ShortRange}
  (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {w : ℝ → ℝ} {b : ℝ}
  (hw : PhyslibColdAtoms.DiluteGas.IsSoft S w b) {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ}
  (hφ : ContDiff ℝ 1 φ) {y : PhyslibColdAtoms.ManyAtoms.Pos 3}
  (hc :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      PhyslibColdAtoms.DiluteGas.eucl (x - y) < S.core → φ x = 0)
  {B : Set (PhyslibColdAtoms.ManyAtoms.Pos 3)} (hB : MeasurableSet B)
  (hs : ∀ x ∈ B, ∀ (t : ℝ), 0 < t → t ≤ 1 → y + t • (x - y) ∈ B) :
  ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in B,
      ENNReal.ofReal
        (S.scatteringLength * (w (PhyslibColdAtoms.DiluteGas.eucl (x - y)) * ‖φ x‖ ^ 2)) ≤
    ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in B,
      ENNReal.ofReal
        (PhyslibColdAtoms.ManyAtoms.gradSq φ x +
          S.U (PhyslibColdAtoms.DiluteGas.eucl (x - y)) * ‖φ x‖ ^ 2)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hw : PhyslibColdAtoms.DiluteGas.IsSoft S w b`
- `hφ : ContDiff ℝ 1 φ`
- `hc : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.eucl (x - y) < S.core → φ x = 0`
- `hB : MeasurableSet B`
- `hs : ∀ x ∈ B, ∀ (t : ℝ), 0 < t → t ≤ 1 → y + t • (x - y) ∈ B`

## C. One atom among many

### `PhyslibColdAtoms.DiluteGas.cell`

The points nearer to `y j` than to every other `y k`.

```lean
def PhyslibColdAtoms.DiluteGas.cell.{u_1} {ι : Type u_1} [DecidableEq ι] (J : Finset ι)
  (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (j : ι) : Set (PhyslibColdAtoms.ManyAtoms.Pos 3)
```

Definition:

```lean
def cell (J : Finset ι) (y : ι → Pos 3) (j : ι) : Set (Pos 3) :=
  {x | ∀ k ∈ J.erase j, eucl (x - y j) < eucl (x - y k)}
```

### `PhyslibColdAtoms.DiluteGas.nearest`

The soft potential between an atom at `x` and the nearest of the atoms at `y j`, `j ∈ J`.

```lean
def PhyslibColdAtoms.DiluteGas.nearest.{u_1} {ι : Type u_1} [DecidableEq ι] (w : ℝ → ℝ) (J : Finset ι)
  (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def nearest (w : ℝ → ℝ) (J : Finset ι) (y : ι → Pos 3) (x : Pos 3) : ℝ :=
  ∑ j ∈ J, if x ∈ cell J y j then w (eucl (x - y j)) else 0
```

### `PhyslibColdAtoms.DiluteGas.measurableSet_cell`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurableSet_cell.{u_1} {ι : Type u_1} [DecidableEq ι] (J : Finset ι)
  (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (j : ι) :
  MeasurableSet (PhyslibColdAtoms.DiluteGas.cell J y j)
```

### `PhyslibColdAtoms.DiluteGas.cell_disjoint`

```lean
theorem PhyslibColdAtoms.DiluteGas.cell_disjoint.{u_1} {ι : Type u_1} [DecidableEq ι] {J : Finset ι}
  (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j) :
  Disjoint (PhyslibColdAtoms.DiluteGas.cell J y i) (PhyslibColdAtoms.DiluteGas.cell J y j)
```

Hypotheses:

- `hi : i ∈ J`
- `hj : j ∈ J`
- `hij : i ≠ j`

### `PhyslibColdAtoms.DiluteGas.cell_star`

A cell is star-shaped about its atom.

```lean
theorem PhyslibColdAtoms.DiluteGas.cell_star.{u_1} {ι : Type u_1} [DecidableEq ι] (J : Finset ι)
  (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (j : ι) {x : PhyslibColdAtoms.ManyAtoms.Pos 3}
  (hx : x ∈ PhyslibColdAtoms.DiluteGas.cell J y j) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
  y j + t • (x - y j) ∈ PhyslibColdAtoms.DiluteGas.cell J y j
```

Hypotheses:

- `hx : x ∈ PhyslibColdAtoms.DiluteGas.cell J y j`
- `h0 : 0 < t`
- `h1 : t ≤ 1`

### `PhyslibColdAtoms.DiluteGas.share`

The share of the kinetic energy of an atom at `x` that is counted: all of it when one of the atoms at
`y j`, `j ∈ J`, is nearer than `R`, and `1 - d` of it otherwise.

```lean
def PhyslibColdAtoms.DiluteGas.share.{u_1} {ι : Type u_1} (d R : ℝ) (J : Finset ι)
  (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def share (d R : ℝ) (J : Finset ι) (y : ι → Pos 3) (x : Pos 3) : ℝ :=
  if ∃ j ∈ J, eucl (x - y j) < R then 1 else 1 - d
```

### `PhyslibColdAtoms.DiluteGas.share_zero`

```lean
theorem PhyslibColdAtoms.DiluteGas.share_zero.{u_1} {ι : Type u_1} (R : ℝ) (J : Finset ι)
  (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.share 0 R J y x = 1
```

### `PhyslibColdAtoms.DiluteGas.share_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.share_nonneg.{u_1} {ι : Type u_1} {d : ℝ} (hd : d ≤ 1) (R : ℝ)
  (J : Finset ι) (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  0 ≤ PhyslibColdAtoms.DiluteGas.share d R J y x
```

Hypotheses:

- `hd : d ≤ 1`

### `PhyslibColdAtoms.DiluteGas.share_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.share_le.{u_1} {ι : Type u_1} {d : ℝ} (hd : 0 ≤ d) (R : ℝ) (J : Finset ι)
  (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.share d R J y x ≤ 1
```

Hypotheses:

- `hd : 0 ≤ d`

### `PhyslibColdAtoms.DiluteGas.share_mono`

More atoms around, more kinetic energy counted.

```lean
theorem PhyslibColdAtoms.DiluteGas.share_mono.{u_1} {ι : Type u_1} {d : ℝ} (hd : 0 ≤ d) (R : ℝ)
  {J K : Finset ι} (h : J ⊆ K) (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.share d R J y x ≤ PhyslibColdAtoms.DiluteGas.share d R K y x
```

Hypotheses:

- `hd : 0 ≤ d`
- `h : J ⊆ K`

### `PhyslibColdAtoms.DiluteGas.share_split`

A share `ε` everywhere and the rest near other atoms is at most the share for `d ≤ 1 - ε`.

```lean
theorem PhyslibColdAtoms.DiluteGas.share_split.{u_1} {ι : Type u_1} {d ε : ℝ} (hd : d ≤ 1 - ε) (R : ℝ)
  (J : Finset ι) (y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  ε + (1 - ε) * PhyslibColdAtoms.DiluteGas.share 1 R J y x ≤
    PhyslibColdAtoms.DiluteGas.share d R J y x
```

Hypotheses:

- `hd : d ≤ 1 - ε`

### `PhyslibColdAtoms.DiluteGas.dyson_among`

**One atom among fixed ones** in a convex region `Λ`: its kinetic energy nearer than `R` to one of
them, and its repulsion from all of them, are at least `a` times the soft potential from the nearest one,
if that vanishes beyond `R`.

```lean
theorem PhyslibColdAtoms.DiluteGas.dyson_among.{u_1} {ι : Type u_1} [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {w : ℝ → ℝ}
  {b : ℝ} (hw : PhyslibColdAtoms.DiluteGas.IsSoft S w b) {φ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℂ}
  (hφ : ContDiff ℝ 1 φ) {J : Finset ι} {y : ι → PhyslibColdAtoms.ManyAtoms.Pos 3}
  (hc :
    ∀ j ∈ J,
      ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        PhyslibColdAtoms.DiluteGas.eucl (x - y j) < S.core → φ x = 0)
  {Λ : Set (PhyslibColdAtoms.ManyAtoms.Pos 3)} (hΛ : Convex ℝ Λ) (hΛm : MeasurableSet Λ)
  (hy : ∀ j ∈ J, y j ∈ Λ) {R : ℝ} (hR : ∀ (r : ℝ), R ≤ r → w r = 0) :
  ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in Λ,
      ENNReal.ofReal
        (S.scatteringLength * (PhyslibColdAtoms.DiluteGas.nearest w J y x * ‖φ x‖ ^ 2)) ≤
    ∫⁻ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in Λ,
      ENNReal.ofReal
        (PhyslibColdAtoms.DiluteGas.share 1 R J y x * PhyslibColdAtoms.ManyAtoms.gradSq φ x +
          ∑ j ∈ J, S.U (PhyslibColdAtoms.DiluteGas.eucl (x - y j)) * ‖φ x‖ ^ 2)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hw : PhyslibColdAtoms.DiluteGas.IsSoft S w b`
- `hφ : ContDiff ℝ 1 φ`
- `hc : ∀ j ∈ J, ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.eucl (x - y j) < S.core → φ x = 0`
- `hΛ : Convex ℝ Λ`
- `hΛm : MeasurableSet Λ`
- `hy : ∀ j ∈ J, y j ∈ Λ`
- `hR : ∀ (r : ℝ), R ≤ r → w r = 0`

## D. All atoms

### `PhyslibColdAtoms.DiluteGas.gradAt`

`|∇ᵢΨ|²` for atoms labelled by any finite set. For `Fin N` it is `ManyAtoms.gradSqAt`.

```lean
def PhyslibColdAtoms.DiluteGas.gradAt.{u_1} {ι : Type u_1} [DecidableEq ι] (i : ι)
  (Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def gradAt (i : ι) (Ψ : (ι → Pos 3) → ℂ) (X : ι → Pos 3) : ℝ :=
  gradSq (fun y => Ψ (update X i y)) (X i)
```

### `PhyslibColdAtoms.DiluteGas.atomDensity`

What the energy density of atom `i` is made of: `|∇ᵢΨ|² + ∑_{j≠i} U(xᵢ - xⱼ)|Ψ|²`.

```lean
def PhyslibColdAtoms.DiluteGas.atomDensity.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) (Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ)
  (i : ι) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def atomDensity (S : ShortRange) (Ψ : (ι → Pos 3) → ℂ) (i : ι) (X : ι → Pos 3) : ℝ :=
  gradAt i Ψ X + ∑ j ∈ univ.erase i, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2
```

### `PhyslibColdAtoms.DiluteGas.partDensity`

The energy density of atom `i`, with a share `d` of its kinetic energy left out where all other atoms
are farther away than `R`.

```lean
def PhyslibColdAtoms.DiluteGas.partDensity.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) (d R : ℝ)
  (Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ) (i : ι)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def partDensity (S : ShortRange) (d R : ℝ) (Ψ : (ι → Pos 3) → ℂ) (i : ι) (X : ι → Pos 3) : ℝ :=
  share d R (univ.erase i) X (X i) * gradAt i Ψ X +
    ∑ j ∈ univ.erase i, S.U (eucl (X i - X j)) * ‖Ψ X‖ ^ 2
```

### `PhyslibColdAtoms.DiluteGas.partDensity_zero`

```lean
theorem PhyslibColdAtoms.DiluteGas.partDensity_zero.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} (R : ℝ)
  (Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ) (i : ι)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.partDensity S 0 R Ψ i X =
    PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X
```

### `PhyslibColdAtoms.DiluteGas.farDensity`

The kinetic energy density `∑ᵢ |∇ᵢΨ|²` of the atoms that are farther than `R` from all others.

```lean
def PhyslibColdAtoms.DiluteGas.farDensity.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (R : ℝ)
  (Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def farDensity (R : ℝ) (Ψ : (ι → Pos 3) → ℂ) (X : ι → Pos 3) : ℝ :=
  ∑ i, (1 - share 1 R (univ.erase i) X (X i)) * gradAt i Ψ X
```

### `PhyslibColdAtoms.DiluteGas.sum_atomDensity_eq`

```lean
theorem PhyslibColdAtoms.DiluteGas.sum_atomDensity_eq.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} (d R : ℝ)
  (Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  ∑ i, PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i X =
    ∑ i, PhyslibColdAtoms.DiluteGas.partDensity S d R Ψ i X +
      d * PhyslibColdAtoms.DiluteGas.farDensity R Ψ X
```

### `PhyslibColdAtoms.DiluteGas.IsWave`

Waves of atoms with the interaction `S`: continuously differentiable, and zero when two atoms are
within the hard core of each other. Nothing is assumed about exchange.

```lean
structure PhyslibColdAtoms.DiluteGas.IsWave.{u_1} {ι : Type u_1} [Fintype ι]
  (S : PhyslibColdAtoms.Scattering.ShortRange) (Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ) :
  Prop
```

Definition:

```lean
structure IsWave (S : ShortRange) (Ψ : (ι → Pos 3) → ℂ) : Prop where
  contDiff : ContDiff ℝ 1 Ψ
  core : ∀ X i j, i ≠ j → eucl (X i - X j) < S.core → Ψ X = 0
```

### `PhyslibColdAtoms.DiluteGas.gradAt_eq`

The gradient of one atom from the derivative of the whole wave.

```lean
theorem PhyslibColdAtoms.DiluteGas.gradAt_eq.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (i : ι)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.gradAt i Ψ X = ∑ a, ‖(fderiv ℝ Ψ X) (Pi.single i (Pi.single a 1))‖ ^ 2
```

Hypotheses:

- `hΨ : ContDiff ℝ 1 Ψ`

### `PhyslibColdAtoms.DiluteGas.continuous_gradAt`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_gradAt.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (i : ι) :
  Continuous (PhyslibColdAtoms.DiluteGas.gradAt i Ψ)
```

Hypotheses:

- `hΨ : ContDiff ℝ 1 Ψ`

### `PhyslibColdAtoms.DiluteGas.gradAt_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.gradAt_nonneg.{u_1} {ι : Type u_1} [DecidableEq ι]
  (Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ) (i : ι)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : 0 ≤ PhyslibColdAtoms.DiluteGas.gradAt i Ψ X
```

### `PhyslibColdAtoms.DiluteGas.IsWave.repulsion_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.IsWave.repulsion_nonneg.{u_1} {ι : Type u_1} [Fintype ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ) (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) {i j : ι} (hij : i ≠ j) :
  0 ≤ S.U (PhyslibColdAtoms.DiluteGas.eucl (X i - X j)) * ‖Ψ X‖ ^ 2
```

Hypotheses:

- `h : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hij : i ≠ j`

### `PhyslibColdAtoms.DiluteGas.measurable_atomDensity`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_atomDensity.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hΨ : ContDiff ℝ 1 Ψ) (i : ι) : Measurable (PhyslibColdAtoms.DiluteGas.atomDensity S Ψ i)
```

Hypotheses:

- `hΨ : ContDiff ℝ 1 Ψ`

### `PhyslibColdAtoms.DiluteGas.measurable_share_at`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_share_at.{u_1} {ι : Type u_1} [Fintype ι] (d R : ℝ)
  (A : Finset ι) (i : ι) : Measurable fun X => PhyslibColdAtoms.DiluteGas.share d R A X (X i)
```

### `PhyslibColdAtoms.DiluteGas.measurable_partDensity`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_partDensity.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ}
  (hΨ : ContDiff ℝ 1 Ψ) (d R : ℝ) (i : ι) :
  Measurable (PhyslibColdAtoms.DiluteGas.partDensity S d R Ψ i)
```

Hypotheses:

- `hΨ : ContDiff ℝ 1 Ψ`

### `PhyslibColdAtoms.DiluteGas.measurable_farDensity`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_farDensity.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : ContDiff ℝ 1 Ψ) (R : ℝ) :
  Measurable (PhyslibColdAtoms.DiluteGas.farDensity R Ψ)
```

Hypotheses:

- `hΨ : ContDiff ℝ 1 Ψ`

### `PhyslibColdAtoms.DiluteGas.farDensity_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.farDensity_nonneg.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (R : ℝ) (Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ)
  (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : 0 ≤ PhyslibColdAtoms.DiluteGas.farDensity R Ψ X
```

### `PhyslibColdAtoms.DiluteGas.softAt`

The soft potential of atom `i` and its nearest neighbour.

```lean
def PhyslibColdAtoms.DiluteGas.softAt.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (w : ℝ → ℝ)
  (i : ι) (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def softAt (w : ℝ → ℝ) (i : ι) (X : ι → Pos 3) : ℝ :=
  nearest w (univ.erase i) X (X i)
```

### `PhyslibColdAtoms.DiluteGas.measurable_softAt`

```lean
theorem PhyslibColdAtoms.DiluteGas.measurable_softAt.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {w : ℝ → ℝ} (hw : Measurable w) (i : ι) : Measurable (PhyslibColdAtoms.DiluteGas.softAt w i)
```

Hypotheses:

- `hw : Measurable w`

### `PhyslibColdAtoms.DiluteGas.dyson_atom`

**Dyson's lemma for one of many moving atoms**, integrated over all positions in `Λ`. Only the kinetic
energy nearer than `R` to another atom is needed.

```lean
theorem PhyslibColdAtoms.DiluteGas.dyson_atom.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {S : PhyslibColdAtoms.Scattering.ShortRange} (hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r) {w : ℝ → ℝ}
  {b : ℝ} (hw : PhyslibColdAtoms.DiluteGas.IsSoft S w b)
  {Ψ : (ι → PhyslibColdAtoms.ManyAtoms.Pos 3) → ℂ} (hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ)
  {Λ : Set (PhyslibColdAtoms.ManyAtoms.Pos 3)} (hΛ : Convex ℝ Λ) (hΛm : MeasurableSet Λ) {R : ℝ}
  (hR : ∀ (r : ℝ), R ≤ r → w r = 0) (i : ι) :
  ∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in Set.univ.pi fun x => Λ,
      ENNReal.ofReal (S.scatteringLength * (PhyslibColdAtoms.DiluteGas.softAt w i X * ‖Ψ X‖ ^ 2)) ≤
    ∫⁻ (X : ι → PhyslibColdAtoms.ManyAtoms.Pos 3) in Set.univ.pi fun x => Λ,
      ENNReal.ofReal (PhyslibColdAtoms.DiluteGas.partDensity S 1 R Ψ i X)
```

Hypotheses:

- `hU : ∀ (r : ℝ), S.core ≤ r → 0 ≤ S.U r`
- `hw : PhyslibColdAtoms.DiluteGas.IsSoft S w b`
- `hΨ : PhyslibColdAtoms.DiluteGas.IsWave S Ψ`
- `hΛ : Convex ℝ Λ`
- `hΛm : MeasurableSet Λ`
- `hR : ∀ (r : ℝ), R ≤ r → w r = 0`
