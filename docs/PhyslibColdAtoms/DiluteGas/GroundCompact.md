# Waves of bounded energy in a trap have a limit

Module `PhyslibColdAtoms.DiluteGas.GroundCompact`, source [`PhyslibColdAtoms/DiluteGas/GroundCompact.lean`](../../../PhyslibColdAtoms/DiluteGas/GroundCompact.lean).

## Overview

Take a sequence of one-atom waves with at most one atom, whose kinetic and potential energies are bounded, in a
trap `w ≥ 0` that grows at infinity. Then a subsequence converges in the mean square and at almost every point.

## Idea

The trap keeps all but `ε` of the atom in a large cube. Divide this cube into small cells. In each cell the wave
differs from its mean by at most the cell size times its slope, and so the means over finitely many cells fix
the wave up to `ε`. The means are bounded, and so finitely many values cover them.

## Key results

* `integral_sq_cells_le` : `∫φ²` over a cube from the means over its cells and the slope.
* `exists_limit_wave` : **a subsequence converges.**

## References

* E. H. Lieb, M. Loss, *Analysis*, 2nd ed. (2001), chapters 8 and 11.

### `PhyslibColdAtoms.DiluteGas.slopeSq`

The squared slope `|∇ψ|²` of a real wave.

```lean
def PhyslibColdAtoms.DiluteGas.slopeSq (ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : ℝ
```

Definition:

```lean
noncomputable def slopeSq (ψ : Pos 3 → ℝ) (x : Pos 3) : ℝ := ∑ a, (fderiv ℝ ψ x (Pi.single a 1)) ^ 2
```

### `PhyslibColdAtoms.DiluteGas.slopeSq_nonneg`

```lean
theorem PhyslibColdAtoms.DiluteGas.slopeSq_nonneg (ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : 0 ≤ PhyslibColdAtoms.DiluteGas.slopeSq ψ x
```

### `PhyslibColdAtoms.DiluteGas.gradSq_eq_slopeSq`

```lean
theorem PhyslibColdAtoms.DiluteGas.gradSq_eq_slopeSq {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : Differentiable ℝ ψ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.ManyAtoms.gradSq (fun y => ↑(ψ y)) x = PhyslibColdAtoms.DiluteGas.slopeSq ψ x
```

Hypotheses:

- `hψ : Differentiable ℝ ψ`

### `PhyslibColdAtoms.DiluteGas.continuous_slopeSq`

```lean
theorem PhyslibColdAtoms.DiluteGas.continuous_slopeSq {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : ContDiff ℝ 1 ψ) : Continuous (PhyslibColdAtoms.DiluteGas.slopeSq ψ)
```

Hypotheses:

- `hψ : ContDiff ℝ 1 ψ`

### `PhyslibColdAtoms.DiluteGas.compactSupport_slopeSq`

```lean
theorem PhyslibColdAtoms.DiluteGas.compactSupport_slopeSq {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hc : HasCompactSupport ψ) : HasCompactSupport (PhyslibColdAtoms.DiluteGas.slopeSq ψ)
```

Hypotheses:

- `hc : HasCompactSupport ψ`

### `PhyslibColdAtoms.DiluteGas.integrable_slopeSq`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_slopeSq {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
  MeasureTheory.Integrable (PhyslibColdAtoms.DiluteGas.slopeSq ψ) MeasureTheory.volume
```

Hypotheses:

- `hψ : ContDiff ℝ 1 ψ`
- `hc : HasCompactSupport ψ`

## A. One cell

### `PhyslibColdAtoms.DiluteGas.integral_cubeUnif`

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_cubeUnif {ℓ : ℝ} (hℓ : 0 < ℓ)
  (g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), g x ∂PhyslibColdAtoms.DiluteGas.cubeUnif ℓ =
    (ℓ ^ 3)⁻¹ * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, g x
```

Hypotheses:

- `hℓ : 0 < ℓ`

### `PhyslibColdAtoms.DiluteGas.integral_sq_cell_le`

The mean and the slope bound a wave in a cell.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_sq_cell_le {ℓ : ℝ} (hℓ : 0 < ℓ)
  {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hψ : ContDiff ℝ 1 ψ) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, ψ x ^ 2 ≤
    (ℓ ^ 3)⁻¹ *
        (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, ψ x) ^ 2 +
      ℓ ^ 2 / 2 *
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ,
          PhyslibColdAtoms.DiluteGas.slopeSq ψ x
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hψ : ContDiff ℝ 1 ψ`

### `PhyslibColdAtoms.DiluteGas.sq_integral_cell_le`

The mean is bounded by the number of atoms in the cell.

```lean
theorem PhyslibColdAtoms.DiluteGas.sq_integral_cell_le {ℓ : ℝ} (hℓ : 0 < ℓ)
  {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hψ : Continuous ψ) :
  (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, ψ x) ^ 2 ≤
    ℓ ^ 3 * ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, ψ x ^ 2
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hψ : Continuous ψ`

## B. A cube of cells

### `PhyslibColdAtoms.DiluteGas.integral_cube_cells`

An integral over a large cube is a sum over its cells.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_cube_cells {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ)
  {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hg : Continuous g) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube (↑M * ℓ), g x =
    ∑ q,
      ∫ (y : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ,
        g (y + PhyslibColdAtoms.DiluteGas.corner ℓ q)
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hg : Continuous g`

### `PhyslibColdAtoms.DiluteGas.fderiv_shift`

```lean
theorem PhyslibColdAtoms.DiluteGas.fderiv_shift (ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ)
  (s x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.slopeSq (fun y => ψ (y + s)) x =
    PhyslibColdAtoms.DiluteGas.slopeSq ψ (x + s)
```

### `PhyslibColdAtoms.DiluteGas.integral_sq_cells_le`

**A wave in a cube from its means over the cells.**

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_sq_cells_le {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ)
  {ψ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hψ : ContDiff ℝ 1 ψ) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube (↑M * ℓ), ψ x ^ 2 ≤
    ∑ q,
        (ℓ ^ 3)⁻¹ *
          (∫ (y : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ,
              ψ (y + PhyslibColdAtoms.DiluteGas.corner ℓ q)) ^
            2 +
      ℓ ^ 2 / 2 *
        ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube (↑M * ℓ),
          PhyslibColdAtoms.DiluteGas.slopeSq ψ x
```

Hypotheses:

- `hℓ : 0 < ℓ`
- `hψ : ContDiff ℝ 1 ψ`

## C. Two waves with nearly the same means

### `PhyslibColdAtoms.DiluteGas.slopeSq_sub_le`

```lean
theorem PhyslibColdAtoms.DiluteGas.slopeSq_sub_le {ψ χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hψ : Differentiable ℝ ψ) (hχ : Differentiable ℝ χ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.slopeSq (fun x => ψ x - χ x) x ≤
    2 * PhyslibColdAtoms.DiluteGas.slopeSq ψ x + 2 * PhyslibColdAtoms.DiluteGas.slopeSq χ x
```

Hypotheses:

- `hψ : Differentiable ℝ ψ`
- `hχ : Differentiable ℝ χ`

### `PhyslibColdAtoms.DiluteGas.integrable_mul_sq`

```lean
theorem PhyslibColdAtoms.DiluteGas.integrable_mul_sq {f v : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hf : Continuous f) (hv : Continuous v) (hc : HasCompactSupport f) :
  MeasureTheory.Integrable (fun x => v x * f x ^ 2) MeasureTheory.volume
```

Hypotheses:

- `hf : Continuous f`
- `hv : Continuous v`
- `hc : HasCompactSupport f`

### `PhyslibColdAtoms.DiluteGas.integral_le_of_two`

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_le_of_two {f a b : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} {B : ℝ}
  (hf : MeasureTheory.Integrable f MeasureTheory.volume)
  (ha : MeasureTheory.Integrable a MeasureTheory.volume)
  (hb : MeasureTheory.Integrable b MeasureTheory.volume)
  (h : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), f x ≤ 2 * a x + 2 * b x)
  (hA : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), a x ≤ B)
  (hB : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), b x ≤ B) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), f x ≤ 4 * B
```

Hypotheses:

- `hf : MeasureTheory.Integrable f MeasureTheory.volume`
- `ha : MeasureTheory.Integrable a MeasureTheory.volume`
- `hb : MeasureTheory.Integrable b MeasureTheory.volume`
- `h : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), f x ≤ 2 * a x + 2 * b x`
- `hA : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), a x ≤ B`
- `hB : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), b x ≤ B`

### `PhyslibColdAtoms.DiluteGas.energy_sub_le`

The energies of the difference of two waves.

```lean
theorem PhyslibColdAtoms.DiluteGas.energy_sub_le {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : Continuous w) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x) {B : ℝ}
  {ψ χ : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
  (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
  (k1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.slopeSq ψ x ≤ B)
  (k2 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.slopeSq χ x ≤ B)
  (p1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * ψ x ^ 2 ≤ B)
  (p2 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * χ x ^ 2 ≤ B) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * (ψ x - χ x) ^ 2 ≤ 4 * B ∧
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
        PhyslibColdAtoms.DiluteGas.slopeSq (fun x => ψ x - χ x) x ≤
      4 * B
```

Hypotheses:

- `hw : Continuous w`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hψ : ContDiff ℝ 1 ψ`
- `hψc : HasCompactSupport ψ`
- `hχ : ContDiff ℝ 1 χ`
- `hχc : HasCompactSupport χ`
- `k1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.slopeSq ψ x ≤ B`
- `k2 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.slopeSq χ x ≤ B`
- `p1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * ψ x ^ 2 ≤ B`
- `p2 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * χ x ^ 2 ≤ B`

### `PhyslibColdAtoms.DiluteGas.setIntegral_shift`

```lean
theorem PhyslibColdAtoms.DiluteGas.setIntegral_shift (s : PhyslibColdAtoms.ManyAtoms.Pos 3)
  (P : Set (PhyslibColdAtoms.ManyAtoms.Pos 3)) (g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in P, g (x - s) =
    ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3) in (fun x => x + s) ⁻¹' P, g x
```

### `PhyslibColdAtoms.DiluteGas.integral_sq_parts_le`

The three small parts of a wave: outside the cube, the slope in the cells, and the means over the cells.

```lean
theorem PhyslibColdAtoms.DiluteGas.integral_sq_parts_le {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : Continuous w) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x) {D : ℝ}
  {d : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hd1 : ContDiff ℝ 1 d) (hdc : HasCompactSupport d)
  (e1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * d x ^ 2 ≤ D)
  (e2 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.slopeSq d x ≤ D)
  {ℓ : ℝ} (hℓ : 0 < ℓ) (M : ℕ) (s : PhyslibColdAtoms.ManyAtoms.Pos 3) {b «δ» : ℝ} (hb : 0 < b)
  (hout :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
      x + s ∉ PhyslibColdAtoms.DiluteGas.cube (↑M * ℓ) → b ≤ w x)
  (hmean :
    ∀ (q : Fin 3 → Fin M),
      |∫ (y : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ,
            d (y + PhyslibColdAtoms.DiluteGas.corner ℓ q - s)| ≤
        «δ») :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), d x ^ 2 ≤
    ↑M ^ 3 * ((ℓ ^ 3)⁻¹ * «δ» ^ 2) + ℓ ^ 2 / 2 * D + b⁻¹ * D
```

Hypotheses:

- `hw : Continuous w`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hd1 : ContDiff ℝ 1 d`
- `hdc : HasCompactSupport d`
- `e1 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * d x ^ 2 ≤ D`
- `e2 : ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.slopeSq d x ≤ D`
- `hℓ : 0 < ℓ`
- `hb : 0 < b`
- `hout : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x + s ∉ PhyslibColdAtoms.DiluteGas.cube (↑M * ℓ) → b ≤ w x`
- `hmean : ∀ (q : Fin 3 → Fin M), |∫ (y : PhyslibColdAtoms.ManyAtoms.Pos 3) in PhyslibColdAtoms.DiluteGas.cube ℓ, d (y + PhyslibColdAtoms.DiluteGas.corner ℓ q - s)| ≤ «δ»`

## D. The limit

### `PhyslibColdAtoms.DiluteGas.exists_cube`

Outside a large cube, the trap is high.

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_cube {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hinf : Filter.Tendsto w (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop)
  (b : ℝ) :
  ∃ L > 0,
    ∃ s,
      ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), x + s ∉ PhyslibColdAtoms.DiluteGas.cube L → b ≤ w x
```

Hypotheses:

- `hinf : Filter.Tendsto w (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop`

### `PhyslibColdAtoms.DiluteGas.exists_labels`

Finitely many labels fix the waves of bounded energy up to `ε`.

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_labels {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : Continuous w) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x)
  (hinf : Filter.Tendsto w (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop)
  {B : ℝ} {ψ : ℕ → PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hψ : ∀ (n : ℕ), ContDiff ℝ 1 (ψ n))
  (hc : ∀ (n : ℕ), HasCompactSupport (ψ n))
  (hk :
    ∀ (n : ℕ),
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.slopeSq (ψ n) x ≤ B)
  (hp : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * ψ n x ^ 2 ≤ B)
  (hN : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ n x ^ 2 ≤ 1) {ε : ℝ} (hε : 0 < ε) :
  ∃ β x F,
    ∀ (m n : ℕ), F m = F n → ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (ψ m x - ψ n x) ^ 2 < ε
```

Hypotheses:

- `hw : Continuous w`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hinf : Filter.Tendsto w (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop`
- `hψ : ∀ (n : ℕ), ContDiff ℝ 1 (ψ n)`
- `hc : ∀ (n : ℕ), HasCompactSupport (ψ n)`
- `hk : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.slopeSq (ψ n) x ≤ B`
- `hp : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * ψ n x ^ 2 ≤ B`
- `hN : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ n x ^ 2 ≤ 1`
- `hε : 0 < ε`

### `PhyslibColdAtoms.DiluteGas.sq_norm_toLp`

```lean
theorem PhyslibColdAtoms.DiluteGas.sq_norm_toLp {u : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hu : MeasureTheory.MemLp u 2 MeasureTheory.volume) :
  ‖MeasureTheory.MemLp.toLp u hu‖ ^ 2 = ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), u x ^ 2
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 MeasureTheory.volume`

### `PhyslibColdAtoms.DiluteGas.abs_integral_mul_le`

The inequality of Cauchy and Schwarz.

```lean
theorem PhyslibColdAtoms.DiluteGas.abs_integral_mul_le {u v : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hu : MeasureTheory.MemLp u 2 MeasureTheory.volume)
  (hv : MeasureTheory.MemLp v 2 MeasureTheory.volume) :
  |∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), u x * v x| ≤
    √(∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), u x ^ 2) *
      √(∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), v x ^ 2)
```

Hypotheses:

- `hu : MeasureTheory.MemLp u 2 MeasureTheory.volume`
- `hv : MeasureTheory.MemLp v 2 MeasureTheory.volume`

### `PhyslibColdAtoms.DiluteGas.exists_limit_wave`

**Waves of bounded energy in a trap that grows at infinity have a limit**: a subsequence converges in the
mean square and at almost every point.

```lean
theorem PhyslibColdAtoms.DiluteGas.exists_limit_wave {w : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hw : Continuous w) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x)
  (hinf : Filter.Tendsto w (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop)
  {B : ℝ} {ψ : ℕ → PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ} (hψ : ∀ (n : ℕ), ContDiff ℝ 1 (ψ n))
  (hc : ∀ (n : ℕ), HasCompactSupport (ψ n))
  (hk :
    ∀ (n : ℕ),
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.slopeSq (ψ n) x ≤ B)
  (hp : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * ψ n x ^ 2 ≤ B)
  (hN : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ n x ^ 2 ≤ 1) :
  ∃ φ,
    MeasureTheory.MemLp φ 2 MeasureTheory.volume ∧
      ∃ k,
        StrictMono k ∧
          Filter.Tendsto (fun n => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), (ψ (k n) x - φ x) ^ 2)
              Filter.atTop (nhds 0) ∧
            ∀ᵐ (x : PhyslibColdAtoms.ManyAtoms.Pos 3),
              Filter.Tendsto (fun n => ψ (k n) x) Filter.atTop (nhds (φ x))
```

Hypotheses:

- `hw : Continuous w`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ w x`
- `hinf : Filter.Tendsto w (Filter.cocompact (PhyslibColdAtoms.ManyAtoms.Pos 3)) Filter.atTop`
- `hψ : ∀ (n : ℕ), ContDiff ℝ 1 (ψ n)`
- `hc : ∀ (n : ℕ), HasCompactSupport (ψ n)`
- `hk : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.slopeSq (ψ n) x ≤ B`
- `hp : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), w x * ψ n x ^ 2 ≤ B`
- `hN : ∀ (n : ℕ), ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), ψ n x ^ 2 ≤ 1`
