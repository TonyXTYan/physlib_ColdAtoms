# A free packet that is set to zero near the core

Module `PhyslibColdAtoms.Scattering.CutPacket`, source [`PhyslibColdAtoms/Scattering/CutPacket.lean`](../../../PhyslibColdAtoms/Scattering/CutPacket.lean).

## Overview

The free packet with the final momenta of a collision, multiplied by a smooth function that is zero near the core and one
farther out, solves the equation of motion of the two atoms up to a source. The source lives where the packet meets the
potential or the cut. The packet leaves that region at least as fast as `1/t²`, and so the source falls like `1/t²`.

## Key results

* `coreCut` : one beyond the core, zero near it, and smooth.
* `farOut` : a square-integrable function that falls like `1/r⁴`.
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
noncomputable def coreCut {a b : ℝ} (ha : 0 < a) (hab : a < b) (x : Space3) : ℂ := 1 - ((⟨a, b, ha, hab⟩ : ContDiffBump (0 : Space3)) x : ℝ)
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
