# A free packet that is set to zero near the core

Module `PhyslibColdAtoms.Scattering.CutPacket`, source [`PhyslibColdAtoms/Scattering/CutPacket.lean`](../../../PhyslibColdAtoms/Scattering/CutPacket.lean).

## Overview

The free packet with the final momenta of a collision, multiplied by a smooth function that is zero near the core and one
farther out, solves the equation of motion of the two atoms up to a source. The source lives where the packet meets the
potential or the cut. The packet leaves that region at least as fast as `1/t²`, and so the source falls like `1/t²`.

## Key results

* `coreCut` : one beyond the core, zero near it, and smooth.
* `coreCutBound` bounds the cut and its derivatives, weighted by `(1 + r)⁶`, in terms of the radii.
* `farOut` : a square-integrable function that falls like `1/r⁴`.
* `LongTail.source_bound` gives the coefficient of `1/t²` in terms of these radii and the potential.
* `LongTail.exists_source_bound` : **the source falls like `1/t²`**, below a fixed square-integrable function.

## Hypotheses

A bounded potential with `|U| ≤ D/r⁶` from some distance on. The amplitude of the packet is zero except for wave numbers from
`k₁ > 0` to `k₂`, and it has two bounded slopes along each ray (`RayBounds`).

## A. A cut near the core

### `PhyslibColdAtoms.Scattering.coreCut`

Zero up to the distance `a` and one beyond `b`.

```lean
def PhyslibColdAtoms.Scattering.coreCut {a b : ℝ} (ha : 0 < a) (hab : a < b)
  (x : PhyslibColdAtoms.Scattering.Space3) : ℂ
```

Definition:

```lean
noncomputable def coreCut {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : Space3) : ℂ :=
  radialSwitch ha hab x
```

### `PhyslibColdAtoms.Scattering.smooth_coreCut`

```lean
theorem PhyslibColdAtoms.Scattering.smooth_coreCut {a b : ℝ} (ha : 0 < a) (hab : a < b) :
  ContDiff ℝ (↑⊤) (PhyslibColdAtoms.Scattering.coreCut ha hab)
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`

### `PhyslibColdAtoms.Scattering.coreCut_near`

```lean
theorem PhyslibColdAtoms.Scattering.coreCut_near {a b : ℝ} (ha : 0 < a) (hab : a < b)
  {x : PhyslibColdAtoms.Scattering.Space3} (hx : ‖x‖ ≤ a) :
  PhyslibColdAtoms.Scattering.coreCut ha hab x = 0
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`
- `hx : ‖x‖ ≤ a`

### `PhyslibColdAtoms.Scattering.norm_coreCut_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_coreCut_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
  (x : PhyslibColdAtoms.Scattering.Space3) : ‖PhyslibColdAtoms.Scattering.coreCut ha hab x‖ ≤ 1
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`

### `PhyslibColdAtoms.Scattering.tsupport_coreCut_mul`

```lean
theorem PhyslibColdAtoms.Scattering.tsupport_coreCut_mul {a b : ℝ} (ha : 0 < a) (hab : a < b) {c : ℝ}
  (hc : c < a) (f : PhyslibColdAtoms.Scattering.Space3 → ℂ) :
  (tsupport fun x => PhyslibColdAtoms.Scattering.coreCut ha hab x * f x) ⊆ {x | c < ‖x‖}
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`
- `hc : c < a`

### `PhyslibColdAtoms.Scattering.coreCutBound`

A common bound for the weighted cutoff, its slopes and Laplacian.
The radial switch makes all three bounds explicit in the two radii.

```lean
def PhyslibColdAtoms.Scattering.coreCutBound {a b : ℝ} (_ha : 0 < a) (_hab : a < b) : ℝ
```

Definition:

```lean
noncomputable def coreCutBound (_ha : 0 < a) (_hab : a < b) : ℝ :=
  let c := 3 / (b ^ 2 - a ^ 2)
  max 1 (max (2 * c * b) (4 * c ^ 2 * b ^ 2 + 6 * c)) * (1 + b) ^ 6
```

### `PhyslibColdAtoms.Scattering.coreCutBound_two_three`

The common weighted bound for the radii used for a unit hard sphere.

```lean
theorem PhyslibColdAtoms.Scattering.coreCutBound_two_three :
  PhyslibColdAtoms.Scattering.coreCutBound ⋯ ⋯ ≤ 70000
```

### `PhyslibColdAtoms.Scattering.coreCut_bound`

Weighted estimates on the entire space. All three quantities vanish beyond `b`.

```lean
theorem PhyslibColdAtoms.Scattering.coreCut_bound {a b : ℝ} (ha : 0 < a) (hab : a < b) :
  0 ≤ PhyslibColdAtoms.Scattering.coreCutBound ha hab ∧
    ∀ (x : PhyslibColdAtoms.Scattering.Space3),
      ‖1 - PhyslibColdAtoms.Scattering.coreCut ha hab x‖ * (1 + ‖x‖) ^ 6 ≤
          PhyslibColdAtoms.Scattering.coreCutBound ha hab ∧
        (∀ (i : Fin 3),
            ‖(fderiv ℝ (PhyslibColdAtoms.Scattering.coreCut ha hab) x)
                    (PhyslibColdAtoms.Scattering.axis i)‖ *
                (1 + ‖x‖) ^ 6 ≤
              PhyslibColdAtoms.Scattering.coreCutBound ha hab) ∧
          ‖Laplacian.laplacian (PhyslibColdAtoms.Scattering.coreCut ha hab) x‖ * (1 + ‖x‖) ^ 6 ≤
            PhyslibColdAtoms.Scattering.coreCutBound ha hab
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`

### `PhyslibColdAtoms.Scattering.exists_coreCut_bound`

One bound for the cut, its slopes and its curvature.

```lean
theorem PhyslibColdAtoms.Scattering.exists_coreCut_bound {a b : ℝ} (ha : 0 < a) (hab : a < b) :
  ∃ B,
    0 ≤ B ∧
      ∀ (x : PhyslibColdAtoms.Scattering.Space3),
        ‖1 - PhyslibColdAtoms.Scattering.coreCut ha hab x‖ * (1 + ‖x‖) ^ 6 ≤ B ∧
          (∀ (i : Fin 3),
              ‖(fderiv ℝ (PhyslibColdAtoms.Scattering.coreCut ha hab) x)
                      (PhyslibColdAtoms.Scattering.axis i)‖ *
                  (1 + ‖x‖) ^ 6 ≤
                B) ∧
            ‖Laplacian.laplacian (PhyslibColdAtoms.Scattering.coreCut ha hab) x‖ * (1 + ‖x‖) ^ 6 ≤ B
```

Hypotheses:

- `ha : 0 < a`
- `hab : a < b`

## B. The source

### `PhyslibColdAtoms.Scattering.farOut`

A square-integrable function that falls like `1/r⁴`.

```lean
def PhyslibColdAtoms.Scattering.farOut (x : PhyslibColdAtoms.Scattering.Space3) : ℝ
```

Definition:

```lean
noncomputable def farOut (x : Space3) : ℝ := ((1 + ‖x‖) ^ 4)⁻¹
```

### `PhyslibColdAtoms.Scattering.farOut_nonneg`

```lean
theorem PhyslibColdAtoms.Scattering.farOut_nonneg (x : PhyslibColdAtoms.Scattering.Space3) :
  0 ≤ PhyslibColdAtoms.Scattering.farOut x
```

### `PhyslibColdAtoms.Scattering.memLp_farOut`

```lean
theorem PhyslibColdAtoms.Scattering.memLp_farOut :
  MeasureTheory.MemLp PhyslibColdAtoms.Scattering.farOut 2 MeasureTheory.volume
```

### `PhyslibColdAtoms.Scattering.mul_sq_le_farOut`

What falls like `1/r⁶` still falls like `1/r⁴` after it is multiplied by `r²`.

```lean
theorem PhyslibColdAtoms.Scattering.mul_sq_le_farOut {y B : ℝ} {x : PhyslibColdAtoms.Scattering.Space3}
  (h : y * (1 + ‖x‖) ^ 6 ≤ B) : y * (1 + ‖x‖) ^ 2 ≤ B * PhyslibColdAtoms.Scattering.farOut x
```

Hypotheses:

- `h : y * (1 + ‖x‖) ^ 6 ≤ B`

### `PhyslibColdAtoms.Scattering.LongTail.potentialBound`

Bounds the potential up to `max R 1` and the tail beyond it, weighted by `(1 + r)⁶`.

```lean
def PhyslibColdAtoms.Scattering.LongTail.potentialBound (L : PhyslibColdAtoms.Scattering.LongTail)
  (R D : ℝ) : ℝ
```

Definition:

```lean
noncomputable def potentialBound (L : LongTail) (R D : ℝ) : ℝ :=
  L.bound * (1 + max R 1) ^ 6 + 64 * |D|
```

### `PhyslibColdAtoms.Scattering.LongTail.potential_bound`

Multiply by the sixth power of one plus the radius to obtain a uniform bound.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.potential_bound {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) :
  0 ≤ L.potentialBound R D ∧ ∀ (r : ℝ), 0 ≤ r → |L.U r| * (1 + r) ^ 6 ≤ L.potentialBound R D
```

Hypotheses:

- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`

### `PhyslibColdAtoms.Scattering.LongTail.exists_potential_bound`

The potential far out.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_potential_bound
  {L : PhyslibColdAtoms.Scattering.LongTail} {D R : ℝ}
  (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) :
  ∃ B, 0 ≤ B ∧ ∀ (r : ℝ), 0 ≤ r → |L.U r| * (1 + r) ^ 6 ≤ B
```

Hypotheses:

- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`

### `PhyslibColdAtoms.Scattering.LongTail.sourceBound`

The coefficient of `M / t²` in the pointwise estimates for the source and the part cut off.
The three terms come from the first derivatives, the Laplacian and the potential.

```lean
def PhyslibColdAtoms.Scattering.LongTail.sourceBound (L : PhyslibColdAtoms.Scattering.LongTail)
  (R D c k₁ k₂ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ℝ
```

Definition:

```lean
noncomputable def sourceBound (L : LongTail) (R D c k₁ k₂ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ℝ :=
  let B := coreCutBound ha hab
  |decay c k₁ k₂ * (2 * (3 * (B * (k₂ + 2))) + B + L.potentialBound R D)|
```

### `PhyslibColdAtoms.Scattering.LongTail.source_bound`

A common pointwise bound for the source of the cut wave and the omitted part.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.source_bound {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {a b c k₁ k₂ : ℝ} (ha : 0 < a)
  (hab : a < b) (hc : 0 < c) :
  have B := L.sourceBound R D c k₁ k₂ ha hab;
  ∀ {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {M t : ℝ},
    PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ →
      PhyslibColdAtoms.Scattering.RayBounds M θ →
        0 < t →
          ∀ (x : PhyslibColdAtoms.Scattering.Space3),
            ‖-(2 *
                          ∑ i,
                            (fderiv ℝ (PhyslibColdAtoms.Scattering.coreCut ha hab) x)
                                (PhyslibColdAtoms.Scattering.axis i) *
                              (fderiv ℝ (PhyslibColdAtoms.Scattering.freePacket θ c t) x)
                                (PhyslibColdAtoms.Scattering.axis i)) -
                      Laplacian.laplacian (PhyslibColdAtoms.Scattering.coreCut ha hab) x *
                        PhyslibColdAtoms.Scattering.freePacket θ c t x +
                    ↑(L.U ‖x‖) *
                      (PhyslibColdAtoms.Scattering.coreCut ha hab x *
                        PhyslibColdAtoms.Scattering.freePacket θ c t x)‖ ≤
                B * M / t ^ 2 * PhyslibColdAtoms.Scattering.farOut x ∧
              ‖PhyslibColdAtoms.Scattering.freePacket θ c t x -
                    PhyslibColdAtoms.Scattering.coreCut ha hab x *
                      PhyslibColdAtoms.Scattering.freePacket θ c t x‖ ≤
                B * M / t ^ 2 * PhyslibColdAtoms.Scattering.farOut x
```

Hypotheses:

- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `ha : 0 < a`
- `hab : a < b`
- `hc : 0 < c`

### `PhyslibColdAtoms.Scattering.LongTail.exists_source_bound`

**The source falls like `1/t²`**: how far a free packet that is set to zero near the core is from a solution.

```lean
theorem PhyslibColdAtoms.Scattering.LongTail.exists_source_bound {L : PhyslibColdAtoms.Scattering.LongTail}
  {D R : ℝ} (hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6) {a b c k₁ k₂ : ℝ} (ha : 0 < a)
  (hab : a < b) (hc : 0 < c) :
  ∃ B,
    0 ≤ B ∧
      ∀ {θ : PhyslibColdAtoms.Scattering.Space3 → ℂ} {M t : ℝ},
        PhyslibColdAtoms.Scattering.IsPacket k₁ k₂ θ →
          PhyslibColdAtoms.Scattering.RayBounds M θ →
            0 < t →
              ∀ (x : PhyslibColdAtoms.Scattering.Space3),
                ‖-(2 *
                              ∑ i,
                                (fderiv ℝ (PhyslibColdAtoms.Scattering.coreCut ha hab) x)
                                    (PhyslibColdAtoms.Scattering.axis i) *
                                  (fderiv ℝ (PhyslibColdAtoms.Scattering.freePacket θ c t) x)
                                    (PhyslibColdAtoms.Scattering.axis i)) -
                          Laplacian.laplacian (PhyslibColdAtoms.Scattering.coreCut ha hab) x *
                            PhyslibColdAtoms.Scattering.freePacket θ c t x +
                        ↑(L.U ‖x‖) *
                          (PhyslibColdAtoms.Scattering.coreCut ha hab x *
                            PhyslibColdAtoms.Scattering.freePacket θ c t x)‖ ≤
                    B * M / t ^ 2 * PhyslibColdAtoms.Scattering.farOut x ∧
                  ‖PhyslibColdAtoms.Scattering.freePacket θ c t x -
                        PhyslibColdAtoms.Scattering.coreCut ha hab x *
                          PhyslibColdAtoms.Scattering.freePacket θ c t x‖ ≤
                    B * M / t ^ 2 * PhyslibColdAtoms.Scattering.farOut x
```

Hypotheses:

- `hD : ∀ (r : ℝ), R < r → |L.U r| ≤ D / r ^ 6`
- `ha : 0 < a`
- `hab : a < b`
- `hc : 0 < c`
