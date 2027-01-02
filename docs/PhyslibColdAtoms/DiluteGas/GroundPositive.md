# A ground state has no zero

Module `PhyslibColdAtoms.DiluteGas.GroundPositive`, source [`PhyslibColdAtoms/DiluteGas/GroundPositive.lean`](../../../PhyslibColdAtoms/DiluteGas/GroundPositive.lean).

## Overview

Let `φ ≥ 0` be a solution of `Δφ = qφ` with a continuous `q`. Then `φ` is positive everywhere or zero
everywhere. This is the strong maximum principle, proved here with the function of Hopf.

## Idea

Take a ball in which `φ > 0`, with a zero of `φ` on its surface. In a shell just inside, `φ` is at least
`δ(e^{-αs} - e^{-αR²})`, with `s` the square of the distance from the centre. That function has a slope at the
surface, but `φ` has a minimum there and so no slope.

## Key results

* `lapR_radial` : `Δ F(|x - y|²) = 6F' + 4sF''`.
* `lapR_nonneg_of_min` : `Δg ≥ 0` at a local minimum.
* `pos_of_equation` : **`φ > 0` everywhere.**

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, section 3.2.

## A. Radial functions

### `PhyslibColdAtoms.DiluteGas.hasFDerivAt_sqDist`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasFDerivAt_sqDist (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  HasFDerivAt PhyslibColdAtoms.DiluteGas.sqDist (2 • PhyslibColdAtoms.DiluteGas.dotL x) x
```

### `PhyslibColdAtoms.DiluteGas.hasFDerivAt_sqDist_sub`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasFDerivAt_sqDist_sub (y x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  HasFDerivAt (fun x => PhyslibColdAtoms.DiluteGas.sqDist (x - y))
    (2 • PhyslibColdAtoms.DiluteGas.dotL (x - y)) x
```

### `PhyslibColdAtoms.DiluteGas.fderiv_radial`

The derivative of a radial function along an axis.

```lean
theorem PhyslibColdAtoms.DiluteGas.fderiv_radial {F : ℝ → ℝ} {F' : ℝ}
  {y x : PhyslibColdAtoms.ManyAtoms.Pos 3}
  (hF : HasDerivAt F F' (PhyslibColdAtoms.DiluteGas.sqDist (x - y))) (a : Fin 3) :
  (fderiv ℝ (fun x => F (PhyslibColdAtoms.DiluteGas.sqDist (x - y))) x) (Pi.single a 1) =
    2 * (x a - y a) * F'
```

Hypotheses:

- `hF : HasDerivAt F F' (PhyslibColdAtoms.DiluteGas.sqDist (x - y))`

### `PhyslibColdAtoms.DiluteGas.lapR_radial`

**The Laplacian of a radial function** of `s = |x - y|²` is `6F' + 4sF''`.

```lean
theorem PhyslibColdAtoms.DiluteGas.lapR_radial {F F' F'' : ℝ → ℝ} (hF : ∀ (s : ℝ), HasDerivAt F (F' s) s)
  (hF' : ∀ (s : ℝ), HasDerivAt F' (F'' s) s) (y x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.lapR (fun x => F (PhyslibColdAtoms.DiluteGas.sqDist (x - y))) x =
    6 * F' (PhyslibColdAtoms.DiluteGas.sqDist (x - y)) +
      4 * PhyslibColdAtoms.DiluteGas.sqDist (x - y) *
        F'' (PhyslibColdAtoms.DiluteGas.sqDist (x - y))
```

Hypotheses:

- `hF : ∀ (s : ℝ), HasDerivAt F (F' s) s`
- `hF' : ∀ (s : ℝ), HasDerivAt F' (F'' s) s`

## B. A minimum

### `PhyslibColdAtoms.DiluteGas.second_deriv_nonneg`

The second derivative is not negative at a minimum.

```lean
theorem PhyslibColdAtoms.DiluteGas.second_deriv_nonneg {h h' : ℝ → ℝ} {h'' : ℝ}
  (h1 : ∀ (t : ℝ), HasDerivAt h (h' t) t) (h2 : HasDerivAt h' h'' 0) (hmin : IsLocalMin h 0) :
  0 ≤ h''
```

Hypotheses:

- `h1 : ∀ (t : ℝ), HasDerivAt h (h' t) t`
- `h2 : HasDerivAt h' h'' 0`
- `hmin : IsLocalMin h 0`

### `PhyslibColdAtoms.DiluteGas.hasDerivAt_line`

```lean
theorem PhyslibColdAtoms.DiluteGas.hasDerivAt_line (p v : PhyslibColdAtoms.ManyAtoms.Pos 3) (t : ℝ) :
  HasDerivAt (fun t => p + t • v) v t
```

### `PhyslibColdAtoms.DiluteGas.lapR_nonneg_of_min`

`Δg ≥ 0` at a local minimum.

```lean
theorem PhyslibColdAtoms.DiluteGas.lapR_nonneg_of_min {g : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hg : ContDiff ℝ 2 g) {p : PhyslibColdAtoms.ManyAtoms.Pos 3} (hmin : IsLocalMin g p) :
  0 ≤ PhyslibColdAtoms.DiluteGas.lapR g p
```

Hypotheses:

- `hg : ContDiff ℝ 2 g`
- `hmin : IsLocalMin g p`

### `PhyslibColdAtoms.DiluteGas.lapR_sub_const_mul`

```lean
theorem PhyslibColdAtoms.DiluteGas.lapR_sub_const_mul {g v : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hg : ContDiff ℝ 2 g) (hv : ContDiff ℝ 2 v) («δ» : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  PhyslibColdAtoms.DiluteGas.lapR (fun x => g x - «δ» * v x) x =
    PhyslibColdAtoms.DiluteGas.lapR g x - «δ» * PhyslibColdAtoms.DiluteGas.lapR v x
```

Hypotheses:

- `hg : ContDiff ℝ 2 g`
- `hv : ContDiff ℝ 2 v`

## C. The function of Hopf

### `PhyslibColdAtoms.DiluteGas.contDiff_sqDist_sub`

```lean
theorem PhyslibColdAtoms.DiluteGas.contDiff_sqDist_sub {n : WithTop ℕ∞}
  (y : PhyslibColdAtoms.ManyAtoms.Pos 3) :
  ContDiff ℝ n fun x => PhyslibColdAtoms.DiluteGas.sqDist (x - y)
```

### `PhyslibColdAtoms.DiluteGas.lapR_hopf_gt`

Far from its centre, a narrow Gaussian grows under `Δ - K`.

```lean
theorem PhyslibColdAtoms.DiluteGas.lapR_hopf_gt {α K A s : ℝ} (hα : 0 < α) (hs : A ≤ s) (hK : 0 ≤ K)
  (hαK : 6 * α + K < 4 * α ^ 2 * A) {b : ℝ} (hb : 0 ≤ b) :
  K * (Real.exp (-(α * s)) - b) <
    6 * (-α * Real.exp (-(α * s))) + 4 * s * (α ^ 2 * Real.exp (-(α * s)))
```

Hypotheses:

- `hα : 0 < α`
- `hs : A ≤ s`
- `hK : 0 ≤ K`
- `hαK : 6 * α + K < 4 * α ^ 2 * A`
- `hb : 0 ≤ b`

### `PhyslibColdAtoms.DiluteGas.pos_of_equation`

**A solution `φ ≥ 0` of `Δφ = qφ` that is not zero everywhere has no zero.**

```lean
theorem PhyslibColdAtoms.DiluteGas.pos_of_equation {φ q : PhyslibColdAtoms.ManyAtoms.Pos 3 → ℝ}
  (hφ : ContDiff ℝ 2 φ) (h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ φ x) (hq : Continuous q)
  (heq : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.lapR φ x = q x * φ x)
  (hne : ∃ x, φ x ≠ 0) (x : PhyslibColdAtoms.ManyAtoms.Pos 3) : 0 < φ x
```

Hypotheses:

- `hφ : ContDiff ℝ 2 φ`
- `h0 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), 0 ≤ φ x`
- `hq : Continuous q`
- `heq : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos 3), PhyslibColdAtoms.DiluteGas.lapR φ x = q x * φ x`
- `hne : ∃ x, φ x ≠ 0`
