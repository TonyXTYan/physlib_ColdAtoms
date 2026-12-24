# The size of a cloud without a trap

Module `PhyslibColdAtoms.TimeOfFlight.Virial`, source [`PhyslibColdAtoms/TimeOfFlight/Virial.lean`](../../../PhyslibColdAtoms/TimeOfFlight/Virial.lean).

## Overview

Let `ψ` solve the time-dependent Gross-Pitaevskii equation with no trap. Along each axis `i` let

`Wᵢ = ∫ xᵢ² |ψ|²`, `Sᵢ = ∫ xᵢ jᵢ`, `Tᵢ = (ħ²/2m) ∫ |∂ᵢψ|²`, `I = ½g ∫ |ψ|⁴`,

with `jᵢ = (ħ/m) Im(ψ* ∂ᵢψ)` the current of atoms. Then

* `hasDerivAt_meanSquare` : `Ẇᵢ = 2 Sᵢ`;
* `hasDerivAt_outflow` : `m Ṡᵢ = 2 Tᵢ + I`.

These are exact; the quantum pressure is included. The waves are those of `GrossPitaevskii.IsGPSolution`:
twice continuously differentiable, and falling off faster than `|x|⁻ᵈ` with the derivatives that occur.
Both follow from `integral_div_eq_zero`: the divergence of an integrable field integrates to zero.

`kinetic_moving` is about any wave: seen from a frame that moves with the velocity `a xᵢ` along axis `i`
the kinetic energy `Tᵢ - m a Sᵢ + ½m a² Wᵢ` is not negative.

## A. The averages

### `PhyslibColdAtoms.GrossPitaevskii.meanSquare`

The mean square `∫ xᵢ² |φ|²`, not divided by the number of atoms.

```lean
def PhyslibColdAtoms.GrossPitaevskii.meanSquare {d : ℕ} (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (i : Fin d) : ℝ
```

Definition:

```lean
noncomputable def meanSquare (φ : Pos d → ℂ) (i : Fin d) : ℝ := ∫ x, x i ^ 2 * ‖φ x‖ ^ 2
```

### `PhyslibColdAtoms.GrossPitaevskii.outflow`

`∫ xᵢ jᵢ` with the current `jᵢ = (ħ/m) Im(φ* ∂ᵢφ)`.

```lean
def PhyslibColdAtoms.GrossPitaevskii.outflow {d : ℕ} (m : ℝ) (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (i : Fin d) : ℝ
```

Definition:

```lean
noncomputable def outflow (m : ℝ) (φ : Pos d → ℂ) (i : Fin d) : ℝ :=
  ℏ / m * ∫ x, x i * ⟪I * φ x, partialD i φ x⟫
```

### `PhyslibColdAtoms.GrossPitaevskii.axisKinetic`

The kinetic energy `(ħ²/2m) ∫ |∂ᵢφ|²` along axis `i`.

```lean
def PhyslibColdAtoms.GrossPitaevskii.axisKinetic {d : ℕ} (m : ℝ)
  (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) (i : Fin d) : ℝ
```

Definition:

```lean
noncomputable def axisKinetic (m : ℝ) (φ : Pos d → ℂ) (i : Fin d) : ℝ :=
  ℏ ^ 2 / (2 * m) * ∫ x, ‖partialD i φ x‖ ^ 2
```

### `PhyslibColdAtoms.GrossPitaevskii.interaction`

The interaction energy `½g ∫ |φ|⁴`.

```lean
def PhyslibColdAtoms.GrossPitaevskii.interaction {d : ℕ} (g : ℝ)
  (φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ) : ℝ
```

Definition:

```lean
noncomputable def interaction (g : ℝ) (φ : Pos d → ℂ) : ℝ := g / 2 * ∫ x, ‖φ x‖ ^ 4
```

### `PhyslibColdAtoms.GrossPitaevskii.kinetic_moving`

**The kinetic energy in a moving frame is not negative**, `Tᵢ - m a Sᵢ + ½m a² Wᵢ ≥ 0`: it is
`(1/2m) ∫ |(-iħ∂ᵢ - m a xᵢ)φ|²`.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.kinetic_moving {d : ℕ} {m : ℝ} (hm : 0 < m)
  {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {i : Fin d}
  (h1 :
    MeasureTheory.Integrable (fun x => ‖PhyslibColdAtoms.ManyAtoms.partialD i φ x‖ ^ 2)
      MeasureTheory.volume)
  (h2 : MeasureTheory.Integrable (fun x => x i ^ 2 * ‖φ x‖ ^ 2) MeasureTheory.volume)
  (h3 :
    MeasureTheory.Integrable
      (fun x => x i * inner ℝ (Complex.I * φ x) (PhyslibColdAtoms.ManyAtoms.partialD i φ x))
      MeasureTheory.volume)
  (a : ℝ) :
  0 ≤
    PhyslibColdAtoms.GrossPitaevskii.axisKinetic m φ i -
        m * a * PhyslibColdAtoms.GrossPitaevskii.outflow m φ i +
      m / 2 * a ^ 2 * PhyslibColdAtoms.GrossPitaevskii.meanSquare φ i
```

Hypotheses:

- `hm : 0 < m`
- `h1 : MeasureTheory.Integrable (fun x => ‖PhyslibColdAtoms.ManyAtoms.partialD i φ x‖ ^ 2) MeasureTheory.volume`
- `h2 : MeasureTheory.Integrable (fun x => x i ^ 2 * ‖φ x‖ ^ 2) MeasureTheory.volume`
- `h3 : MeasureTheory.Integrable (fun x => x i * inner ℝ (Complex.I * φ x) (PhyslibColdAtoms.ManyAtoms.partialD i φ x)) MeasureTheory.volume`

## B. The divergence of an integrable field

### `PhyslibColdAtoms.GrossPitaevskii.integral_div_eq_zero`

**A field that is integrable, and whose divergence is, has no net divergence.**

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.integral_div_eq_zero {d : ℕ}
  {f : Fin d → PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} (hf : ∀ (a : Fin d), ContDiff ℝ 1 (f a))
  (hi : ∀ (a : Fin d), MeasureTheory.Integrable (f a) MeasureTheory.volume)
  (hd :
    MeasureTheory.Integrable (fun x => ∑ a, (fderiv ℝ (f a) x) (Pi.single a 1))
      MeasureTheory.volume) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ∑ a, (fderiv ℝ (f a) x) (Pi.single a 1) = 0
```

Hypotheses:

- `hf : ∀ (a : Fin d), ContDiff ℝ 1 (f a)`
- `hi : ∀ (a : Fin d), MeasureTheory.Integrable (f a) MeasureTheory.volume`
- `hd : MeasureTheory.Integrable (fun x => ∑ a, (fderiv ℝ (f a) x) (Pi.single a 1)) MeasureTheory.volume`

## C. Derivatives of products

### `PhyslibColdAtoms.GrossPitaevskii.fderiv_inner_axis`

The derivative of an inner product along an axis.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.fderiv_inner_axis {d : ℕ}
  {u w : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} {x : PhyslibColdAtoms.ManyAtoms.Pos d}
  (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) (a : Fin d) :
  (fderiv ℝ (fun x => inner ℝ (u x) (w x)) x) (Pi.single a 1) =
    inner ℝ (u x) (PhyslibColdAtoms.ManyAtoms.partialD a w x) +
      inner ℝ (PhyslibColdAtoms.ManyAtoms.partialD a u x) (w x)
```

Hypotheses:

- `hu : DifferentiableAt ℝ u x`
- `hw : DifferentiableAt ℝ w x`

### `PhyslibColdAtoms.GrossPitaevskii.contDiff_coord`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.contDiff_coord {d : ℕ} (i : Fin d) {n : WithTop ℕ∞} :
  ContDiff ℝ n fun x => x i
```

### `PhyslibColdAtoms.GrossPitaevskii.fderiv_coord_mul`

The derivative of a coordinate times a function along an axis.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.fderiv_coord_mul {d : ℕ} {F : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {x : PhyslibColdAtoms.ManyAtoms.Pos d} (hF : DifferentiableAt ℝ F x) (i a : Fin d) :
  (fderiv ℝ (fun x => x i * F x) x) (Pi.single a 1) =
    x i * (fderiv ℝ F x) (Pi.single a 1) + (if i = a then 1 else 0) * F x
```

Hypotheses:

- `hF : DifferentiableAt ℝ F x`

### `PhyslibColdAtoms.GrossPitaevskii.partialD_comm`

Second derivatives commute.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.partialD_comm {d : ℕ} {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : ContDiff ℝ 2 φ) (a i : Fin d) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.ManyAtoms.partialD a (PhyslibColdAtoms.ManyAtoms.partialD i φ) x =
    PhyslibColdAtoms.ManyAtoms.partialD i (PhyslibColdAtoms.ManyAtoms.partialD a φ) x
```

Hypotheses:

- `h : ContDiff ℝ 2 φ`

## D. Integrability

### `PhyslibColdAtoms.GrossPitaevskii.abs_coord_le`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.abs_coord_le {d : ℕ} (x : PhyslibColdAtoms.ManyAtoms.Pos d)
  (i : Fin d) : |x i| ≤ ‖x‖
```

### `PhyslibColdAtoms.GrossPitaevskii.weight_falloff_le`

A weight `|x|²` does not spoil the fall-off of a product of two functions.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.weight_falloff_le {d : ℕ} {r : ℝ} (hr : 2 ≤ r)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  (1 + ‖x‖) ^ 2 * PhyslibColdAtoms.GrossPitaevskii.falloff r x ^ 2 ≤
    PhyslibColdAtoms.GrossPitaevskii.falloff r x
```

Hypotheses:

- `hr : 2 ≤ r`

### `PhyslibColdAtoms.GrossPitaevskii.weighted_bound`

A product of two functions that fall off, with a weight of at most `(1 + |x|)²`.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.weighted_bound {d : ℕ} {C r p : ℝ} (hC : 0 ≤ C) (hr : 2 ≤ r)
  {x : PhyslibColdAtoms.ManyAtoms.Pos d} {u w : ℂ} (hp : |p| ≤ (1 + ‖x‖) ^ 2)
  (h1 : ‖u‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x)
  (h2 : ‖w‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x) :
  |p * inner ℝ u w| ≤ C ^ 2 * PhyslibColdAtoms.GrossPitaevskii.falloff r x
```

Hypotheses:

- `hC : 0 ≤ C`
- `hr : 2 ≤ r`
- `hp : |p| ≤ (1 + ‖x‖) ^ 2`
- `h1 : ‖u‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x`
- `h2 : ‖w‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x`

### `PhyslibColdAtoms.GrossPitaevskii.abs_coord_weight`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.abs_coord_weight {d : ℕ} (x : PhyslibColdAtoms.ManyAtoms.Pos d)
  (i : Fin d) : |x i| ≤ (1 + ‖x‖) ^ 2
```

### `PhyslibColdAtoms.GrossPitaevskii.sq_coord_weight`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.sq_coord_weight {d : ℕ} (x : PhyslibColdAtoms.ManyAtoms.Pos d)
  (i : Fin d) : |x i ^ 2| ≤ (1 + ‖x‖) ^ 2
```

### `PhyslibColdAtoms.GrossPitaevskii.weighted_integrable`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.weighted_integrable {d : ℕ} {C r : ℝ} (hC : 0 ≤ C) (hr : ↑d < r)
  (hr2 : 2 ≤ r) {p : PhyslibColdAtoms.ManyAtoms.Pos d → ℝ}
  {u w : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ} (cp : Continuous p) (cu : Continuous u)
  (cw : Continuous w) (hp : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |p x| ≤ (1 + ‖x‖) ^ 2)
  (h1 :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      ‖u x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x)
  (h2 :
    ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
      ‖w x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x) :
  MeasureTheory.Integrable (fun x => p x * inner ℝ (u x) (w x)) MeasureTheory.volume
```

Hypotheses:

- `hC : 0 ≤ C`
- `hr : ↑d < r`
- `hr2 : 2 ≤ r`
- `cp : Continuous p`
- `cu : Continuous u`
- `cw : Continuous w`
- `hp : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |p x| ≤ (1 + ‖x‖) ^ 2`
- `h1 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖u x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x`
- `h2 : ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), ‖w x‖ ≤ C * PhyslibColdAtoms.GrossPitaevskii.falloff r x`

### `PhyslibColdAtoms.GrossPitaevskii.inner_I_swap`

`⟪iu, v⟫ = -⟪iv, u⟫`.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.inner_I_swap (u w : ℂ) :
  inner ℝ (Complex.I * u) w = -inner ℝ (Complex.I * w) u
```

### `PhyslibColdAtoms.GrossPitaevskii.inner_I_self`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.inner_I_self (u : ℂ) : inner ℝ (Complex.I * u) u = 0
```

### `PhyslibColdAtoms.GrossPitaevskii.hasDerivAt_integral_of_falloff`

An average may be differentiated in time under one integrable bound.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.hasDerivAt_integral_of_falloff {d : ℕ}
  {F F' : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℝ} {t : ℝ} {S : Set ℝ} (hS : S ∈ nhds t) {K r : ℝ}
  (hr : ↑d < r) (cF : ∀ (s : ℝ), Continuous (F s))
  (hi : MeasureTheory.Integrable (F t) MeasureTheory.volume) (cF' : Continuous (F' t))
  (hb :
    ∀ s ∈ S,
      ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
        |F' s x| ≤ K * PhyslibColdAtoms.GrossPitaevskii.falloff r x)
  (hF : ∀ (s : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d), HasDerivAt (fun s => F s x) (F' s x) s) :
  HasDerivAt (fun s => ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), F s x)
    (∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), F' t x) t
```

Hypotheses:

- `hS : S ∈ nhds t`
- `hr : ↑d < r`
- `cF : ∀ (s : ℝ), Continuous (F s)`
- `hi : MeasureTheory.Integrable (F t) MeasureTheory.volume`
- `cF' : Continuous (F' t)`
- `hb : ∀ s ∈ S, ∀ (x : PhyslibColdAtoms.ManyAtoms.Pos d), |F' s x| ≤ K * PhyslibColdAtoms.GrossPitaevskii.falloff r x`
- `hF : ∀ (s : ℝ) (x : PhyslibColdAtoms.ManyAtoms.Pos d), HasDerivAt (fun s => F s x) (F' s x) s`

### `PhyslibColdAtoms.GrossPitaevskii.Below`

The solution and the derivatives that occur, all below one integrable function near time `t`.

```lean
def PhyslibColdAtoms.GrossPitaevskii.Below {d : ℕ} (ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ)
  (C r s : ℝ) : Prop
```

Definition:

```lean
def Below (ψ : ℝ → Pos d → ℂ) (C r : ℝ) (s : ℝ) : Prop := ∀ x,
  ‖ψ s x‖ ≤ C * falloff r x ∧ ‖deriv (fun s => ψ s x) s‖ ≤ C * falloff r x ∧
    ∀ a, ‖partialD a (ψ s) x‖ ≤ C * falloff r x ∧ ‖partialD a (partialD a (ψ s)) x‖ ≤ C * falloff r x ∧
      ‖partialD a (fun y => deriv (fun s => ψ s y) s) x‖ ≤ C * falloff r x
```

### `PhyslibColdAtoms.GrossPitaevskii.below`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.below {d : ℕ} {m g : ℝ}
  {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g (fun x => 0) ψ) (t : ℝ) :
  ∃ C r, 0 ≤ C ∧ ↑d < r ∧ ∀ᶠ (s : ℝ) in nhds t, PhyslibColdAtoms.GrossPitaevskii.Below ψ C r s
```

Hypotheses:

- `h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g (fun x => 0) ψ`

## E. The two equations

### `PhyslibColdAtoms.GrossPitaevskii.norm_I_mul`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.norm_I_mul (u : ℂ) : ‖Complex.I * u‖ = ‖u‖
```

### `PhyslibColdAtoms.GrossPitaevskii.partialD_I_mul`

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.partialD_I_mul {d : ℕ} {φ : PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (hφ : ContDiff ℝ 1 φ) (a : Fin d) (x : PhyslibColdAtoms.ManyAtoms.Pos d) :
  PhyslibColdAtoms.ManyAtoms.partialD a (fun x => Complex.I * φ x) x =
    Complex.I * PhyslibColdAtoms.ManyAtoms.partialD a φ x
```

Hypotheses:

- `hφ : ContDiff ℝ 1 φ`

### `PhyslibColdAtoms.GrossPitaevskii.inner_free`

The equation without a trap, inside an inner product.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.inner_free {d : ℕ} {m g : ℝ}
  {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g (fun x => 0) ψ) (t : ℝ)
  (x : PhyslibColdAtoms.ManyAtoms.Pos d) (z : ℂ) :
  ↑Constants.ℏ * inner ℝ (Complex.I * deriv (fun s => ψ s x) t) z =
    -(↑Constants.ℏ ^ 2 / (2 * m) * inner ℝ (PhyslibColdAtoms.GrossPitaevskii.lap (ψ t) x) z) +
      g * ‖ψ t x‖ ^ 2 * inner ℝ (ψ t x) z
```

Hypotheses:

- `h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g (fun x => 0) ψ`

### `PhyslibColdAtoms.GrossPitaevskii.integral_sq_deriv`

`∫ xᵢ² Re(ψ* ∂ₜψ) = (ħ/m) ∫ xᵢ Im(ψ* ∂ᵢψ)`.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.integral_sq_deriv {d : ℕ} {m g : ℝ}
  {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g (fun x => 0) ψ) (hd : 2 ≤ d) (t : ℝ)
  (i : Fin d) :
  ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d), x i ^ 2 * inner ℝ (ψ t x) (deriv (fun s => ψ s x) t) =
    PhyslibColdAtoms.GrossPitaevskii.outflow m (ψ t) i
```

Hypotheses:

- `h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g (fun x => 0) ψ`
- `hd : 2 ≤ d`

### `PhyslibColdAtoms.GrossPitaevskii.hasDerivAt_meanSquare`

**The mean square grows by the current**, `Ẇᵢ = 2 Sᵢ`.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.hasDerivAt_meanSquare {d : ℕ} {m g : ℝ}
  {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g (fun x => 0) ψ) (hd : 2 ≤ d) (t : ℝ)
  (i : Fin d) :
  HasDerivAt (fun t => PhyslibColdAtoms.GrossPitaevskii.meanSquare (ψ t) i)
    (2 * PhyslibColdAtoms.GrossPitaevskii.outflow m (ψ t) i) t
```

Hypotheses:

- `h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g (fun x => 0) ψ`
- `hd : 2 ≤ d`

### `PhyslibColdAtoms.GrossPitaevskii.integral_outflow_deriv`

The change of the current, before the integral is taken apart.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.integral_outflow_deriv {d : ℕ} {m g : ℝ}
  {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g (fun x => 0) ψ) (hd : 2 ≤ d) (t : ℝ)
  (i : Fin d) :
  ↑Constants.ℏ *
      ∫ (x : PhyslibColdAtoms.ManyAtoms.Pos d),
        x i *
          (inner ℝ (Complex.I * deriv (fun s => ψ s x) t)
              (PhyslibColdAtoms.ManyAtoms.partialD i (ψ t) x) +
            inner ℝ (Complex.I * ψ t x)
              (PhyslibColdAtoms.ManyAtoms.partialD i (fun y => deriv (fun s => ψ s y) t) x)) =
    2 * PhyslibColdAtoms.GrossPitaevskii.axisKinetic m (ψ t) i +
      PhyslibColdAtoms.GrossPitaevskii.interaction g (ψ t)
```

Hypotheses:

- `h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g (fun x => 0) ψ`
- `hd : 2 ≤ d`

### `PhyslibColdAtoms.GrossPitaevskii.hasDerivAt_outflow`

**The current grows by the kinetic and the interaction energy**, `m Ṡᵢ = 2 Tᵢ + I`.

```lean
theorem PhyslibColdAtoms.GrossPitaevskii.hasDerivAt_outflow {d : ℕ} {m g : ℝ}
  {ψ : ℝ → PhyslibColdAtoms.ManyAtoms.Pos d → ℂ}
  (h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g (fun x => 0) ψ) (hd : 2 ≤ d) (t : ℝ)
  (i : Fin d) :
  HasDerivAt (fun t => PhyslibColdAtoms.GrossPitaevskii.outflow m (ψ t) i)
    ((2 * PhyslibColdAtoms.GrossPitaevskii.axisKinetic m (ψ t) i +
        PhyslibColdAtoms.GrossPitaevskii.interaction g (ψ t)) /
      m)
    t
```

Hypotheses:

- `h : PhyslibColdAtoms.GrossPitaevskii.IsGPSolution m g (fun x => 0) ψ`
- `hd : 2 ≤ d`
