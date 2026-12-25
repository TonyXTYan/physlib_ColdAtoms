# A unitary flow from the inverse of its generator

Module `PhyslibColdAtoms.Scattering.UnitaryFlow`, source [`PhyslibColdAtoms/Scattering/UnitaryFlow.lean`](../../../PhyslibColdAtoms/Scattering/UnitaryFlow.lean).

## Overview

Let `R` be a bounded self-adjoint operator whose values come close to every vector. The function `x e^{-it/x}` is
continuous, also at zero, so `R e^{-it/R}` is defined by the continuous functional calculus. It keeps the norm of
`R x`, so there is a map `U t` with `U t (R x) = R e^{-it/R} x`. These maps are the flow in time with the generator
`1/R`.

## Key results

* `damped`, `smoothed` : `x e^{-it/x}` and `R e^{-it/R}`.
* `norm_smoothed` : `‖R e^{-it/R} x‖ = ‖R x‖`.
* `hasDerivAt_smoothed` : the slope of `R² e^{-it/R} x` in time is `-i R e^{-it/R} x`.
* `exists_flow` : **the flow**: linear, keeps the norm, adds up in time, continuous in time, and
  `i ∂(R U)/∂t = U`.

### `PhyslibColdAtoms.Scattering.phase`

The phase `e^{-it/x}`.

```lean
def PhyslibColdAtoms.Scattering.phase (t x : ℝ) : ℂ
```

Definition:

```lean
noncomputable def phase (t : ℝ) (x : ℝ) : ℂ := Complex.exp ((-(t / x) : ℝ) * Complex.I)
```

### `PhyslibColdAtoms.Scattering.norm_phase`

```lean
theorem PhyslibColdAtoms.Scattering.norm_phase (t x : ℝ) : ‖PhyslibColdAtoms.Scattering.phase t x‖ = 1
```

### `PhyslibColdAtoms.Scattering.phase_zero`

```lean
theorem PhyslibColdAtoms.Scattering.phase_zero (x : ℝ) : PhyslibColdAtoms.Scattering.phase 0 x = 1
```

### `PhyslibColdAtoms.Scattering.phase_mul`

```lean
theorem PhyslibColdAtoms.Scattering.phase_mul (s t x : ℝ) :
  PhyslibColdAtoms.Scattering.phase s x * PhyslibColdAtoms.Scattering.phase t x =
    PhyslibColdAtoms.Scattering.phase (s + t) x
```

### `PhyslibColdAtoms.Scattering.conj_phase_mul`

```lean
theorem PhyslibColdAtoms.Scattering.conj_phase_mul (t x : ℝ) :
  (starRingEnd ℂ) (PhyslibColdAtoms.Scattering.phase t x) * PhyslibColdAtoms.Scattering.phase t x =
    1
```

### `PhyslibColdAtoms.Scattering.continuousAt_phase`

```lean
theorem PhyslibColdAtoms.Scattering.continuousAt_phase (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
  ContinuousAt (PhyslibColdAtoms.Scattering.phase t) x
```

Hypotheses:

- `hx : x ≠ 0`

### `PhyslibColdAtoms.Scattering.damped`

`x e^{-it/x}`, continued by zero.

```lean
def PhyslibColdAtoms.Scattering.damped (t : ℝ) (z : ℂ) : ℂ
```

Definition:

```lean
noncomputable def damped (t : ℝ) (z : ℂ) : ℂ := z.re * phase t z.re
```

### `PhyslibColdAtoms.Scattering.continuous_damped`

```lean
theorem PhyslibColdAtoms.Scattering.continuous_damped (t : ℝ) :
  Continuous (PhyslibColdAtoms.Scattering.damped t)
```

### `PhyslibColdAtoms.Scattering.norm_exp_sub_one_le`

`|e^{-iu} - 1| ≤ |u|`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_exp_sub_one_le (u : ℝ) : ‖Complex.exp (↑u * Complex.I) - 1‖ ≤ |u|
```

### `PhyslibColdAtoms.Scattering.norm_damped_sub_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_damped_sub_le (s t : ℝ) (z : ℂ) :
  ‖PhyslibColdAtoms.Scattering.damped s z - PhyslibColdAtoms.Scattering.damped t z‖ ≤ |s - t|
```

### `PhyslibColdAtoms.Scattering.norm_exp_sub_one_sub_le`

`|e^{-iu} - 1 + iu| ≤ u²`.

```lean
theorem PhyslibColdAtoms.Scattering.norm_exp_sub_one_sub_le (u : ℝ) :
  ‖Complex.exp (↑u * Complex.I) - 1 - ↑u * Complex.I‖ ≤ u ^ 2
```

### `PhyslibColdAtoms.Scattering.norm_damped_deriv_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_damped_deriv_le (s t : ℝ) (z : ℂ) :
  ‖↑z.re * PhyslibColdAtoms.Scattering.damped s z - ↑z.re * PhyslibColdAtoms.Scattering.damped t z -
        (↑(s - t) * -Complex.I) • PhyslibColdAtoms.Scattering.damped t z‖ ≤
    (s - t) ^ 2
```

### `PhyslibColdAtoms.Scattering.smoothed`

`R e^{-it/R}`.

```lean
def PhyslibColdAtoms.Scattering.smoothed.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (R : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H
```

Definition:

```lean
noncomputable def smoothed (R : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H := cfc (damped t) R
```

### `PhyslibColdAtoms.Scattering.eq_cfc_re`

```lean
theorem PhyslibColdAtoms.Scattering.eq_cfc_re.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) :
  cfc (fun z => ↑z.re) R = R
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibColdAtoms.Scattering.mul_smoothed`

```lean
theorem PhyslibColdAtoms.Scattering.mul_smoothed.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) (t : ℝ) :
  R * PhyslibColdAtoms.Scattering.smoothed R t =
    cfc (fun z => ↑z.re * PhyslibColdAtoms.Scattering.damped t z) R
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibColdAtoms.Scattering.smoothed_mul_smoothed`

```lean
theorem PhyslibColdAtoms.Scattering.smoothed_mul_smoothed.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) (s t : ℝ) :
  PhyslibColdAtoms.Scattering.smoothed R s * PhyslibColdAtoms.Scattering.smoothed R t =
    R * PhyslibColdAtoms.Scattering.smoothed R (s + t)
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibColdAtoms.Scattering.smoothed_comp`

```lean
theorem PhyslibColdAtoms.Scattering.smoothed_comp.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) (s t : ℝ)
  (x : H) :
  (PhyslibColdAtoms.Scattering.smoothed R s) ((PhyslibColdAtoms.Scattering.smoothed R t) x) =
    R ((PhyslibColdAtoms.Scattering.smoothed R (s + t)) x)
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibColdAtoms.Scattering.smoothed_apply_comm`

```lean
theorem PhyslibColdAtoms.Scattering.smoothed_apply_comm.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (t : ℝ) (x : H) (hR : IsSelfAdjoint R) :
  (PhyslibColdAtoms.Scattering.smoothed R t) (R x) =
    R ((PhyslibColdAtoms.Scattering.smoothed R t) x)
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibColdAtoms.Scattering.smoothed_zero`

```lean
theorem PhyslibColdAtoms.Scattering.smoothed_zero.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) :
  PhyslibColdAtoms.Scattering.smoothed R 0 = R
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibColdAtoms.Scattering.norm_smoothed`

```lean
theorem PhyslibColdAtoms.Scattering.norm_smoothed.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) (t : ℝ) (x : H) :
  ‖(PhyslibColdAtoms.Scattering.smoothed R t) x‖ = ‖R x‖
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibColdAtoms.Scattering.norm_smoothed_sub_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_smoothed_sub_le.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (s t : ℝ) (x : H) :
  ‖(PhyslibColdAtoms.Scattering.smoothed R s) x - (PhyslibColdAtoms.Scattering.smoothed R t) x‖ ≤
    |s - t| * ‖x‖
```

Hypotheses:

- `[CompleteSpace H]`

### `PhyslibColdAtoms.Scattering.norm_cfc_comb_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_cfc_comb_le.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) {f g h : ℂ → ℂ}
  (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (c : ℂ) {C : ℝ} (hC : 0 ≤ C)
  (hb : ∀ (z : ℂ), ‖f z - g z - c • h z‖ ≤ C) : ‖cfc f R - cfc g R - c • cfc h R‖ ≤ C
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`
- `hf : Continuous f`
- `hg : Continuous g`
- `hh : Continuous h`
- `hC : 0 ≤ C`
- `hb : ∀ (z : ℂ), ‖f z - g z - c • h z‖ ≤ C`

### `PhyslibColdAtoms.Scattering.norm_smoothed_deriv_le`

```lean
theorem PhyslibColdAtoms.Scattering.norm_smoothed_deriv_le.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) (s t : ℝ)
  (x : H) :
  ‖R ((PhyslibColdAtoms.Scattering.smoothed R s) x) -
          R ((PhyslibColdAtoms.Scattering.smoothed R t) x) -
        ↑(s - t) • -Complex.I • (PhyslibColdAtoms.Scattering.smoothed R t) x‖ ≤
    (s - t) ^ 2 * ‖x‖
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibColdAtoms.Scattering.hasDerivAt_smoothed`

```lean
theorem PhyslibColdAtoms.Scattering.hasDerivAt_smoothed.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsSelfAdjoint R) (t : ℝ) (x : H) :
  HasDerivAt (fun t => R ((PhyslibColdAtoms.Scattering.smoothed R t) x))
    (-Complex.I • (PhyslibColdAtoms.Scattering.smoothed R t) x) t
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`

### `PhyslibColdAtoms.Scattering.exists_flow`

**A unitary flow from the inverse of its generator.** For a self-adjoint `R` with dense range there are maps
`U t` that keep the norm, add up in time, move every start continuously, and follow `i ∂(R U)/∂t = U`.

```lean
theorem PhyslibColdAtoms.Scattering.exists_flow.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H} (hR : IsSelfAdjoint R)
  (hd : DenseRange ⇑R) :
  ∃ U,
    (∀ (x : H), (U 0) x = x) ∧
      (∀ (s t : ℝ) (x : H), (U s) ((U t) x) = (U (s + t)) x) ∧
        (∀ (t : ℝ) (x : H), ‖(U t) x‖ = ‖x‖) ∧
          (∀ (x : H), Continuous fun t => (U t) x) ∧
            (∀ (t : ℝ) (x : H), R ((U t) x) = (U t) (R x)) ∧
              ∀ (x : H) (t : ℝ), HasDerivAt (fun t => R ((U t) x)) (-Complex.I • (U t) x) t
```

Hypotheses:

- `[CompleteSpace H]`
- `hR : IsSelfAdjoint R`
- `hd : DenseRange ⇑R`
