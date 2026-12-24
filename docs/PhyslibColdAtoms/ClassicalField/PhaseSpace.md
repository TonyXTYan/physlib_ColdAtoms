# Integration by parts against a Gibbs weight

Module `PhyslibColdAtoms.ClassicalField.PhaseSpace`, source [`PhyslibColdAtoms/ClassicalField/PhaseSpace.lean`](../../../PhyslibColdAtoms/ClassicalField/PhaseSpace.lean).

## Overview

The states of a classical field with finitely many modes form a finite-dimensional real vector space
`E` (two real numbers per mode). This file has the one tool that all the equilibrium statements rest
on: for a vector field `X` on `E` and the weight `e^{-U}`, with `U` the energy in units of `kT`,

  `∫ (Xf + f div X - f XU) e^{-U} = 0`.

Here `Xf` is the derivative of `f` along `X`.

## Key results

* `along`, `divergence` : `Xf` and `div X`.
* `Confined` : `U` is smooth, grows at most like a power, and is at least `a‖x‖² - b` with `a > 0`.
* `Confined.integrable` : then every function of at most polynomial growth can be integrated against
  `e^{-U}`; in particular the partition function is finite.
* `integral_along` : the identity above.
* `integral_along_mul` : for `div X = 0`, `∫ (Xf) g e^{-U} = -∫ f (Xg - g XU) e^{-U}`.

## A. Polynomial growth

### `PhyslibColdAtoms.ClassicalField.PolyBound`

`f` grows at most like a power of `‖x‖`.

```lean
def PhyslibColdAtoms.ClassicalField.PolyBound.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] (f : E → F) : Prop
```

Definition:

```lean
def PolyBound (f : E → F) : Prop := ∃ (k : ℕ) (C : ℝ), ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ k
```

### `PhyslibColdAtoms.ClassicalField.one_le_growth`

```lean
theorem PhyslibColdAtoms.ClassicalField.one_le_growth.{u_1} {E : Type u_1} [NormedAddCommGroup E] (x : E)
  (k : ℕ) : 1 ≤ (1 + ‖x‖) ^ k
```

### `PhyslibColdAtoms.ClassicalField.PolyBound.exists_nonneg`

The constant can be taken nonnegative.

```lean
theorem PhyslibColdAtoms.ClassicalField.PolyBound.exists_nonneg.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {f : E → F}
  (h : PhyslibColdAtoms.ClassicalField.PolyBound f) :
  ∃ k C, 0 ≤ C ∧ ∀ (x : E), ‖f x‖ ≤ C * (1 + ‖x‖) ^ k
```

Hypotheses:

- `h : PhyslibColdAtoms.ClassicalField.PolyBound f`

### `PhyslibColdAtoms.ClassicalField.PolyBound.of_le`

```lean
theorem PhyslibColdAtoms.ClassicalField.PolyBound.of_le.{u_1, u_2, u_3} {E : Type u_1} {F : Type u_2}
  {G : Type u_3} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] {f : E → F}
  {g : E → G} (hg : PhyslibColdAtoms.ClassicalField.PolyBound g) (h : ∀ (x : E), ‖f x‖ ≤ ‖g x‖) :
  PhyslibColdAtoms.ClassicalField.PolyBound f
```

Hypotheses:

- `hg : PhyslibColdAtoms.ClassicalField.PolyBound g`
- `h : ∀ (x : E), ‖f x‖ ≤ ‖g x‖`

### `PhyslibColdAtoms.ClassicalField.polyBound_const`

```lean
theorem PhyslibColdAtoms.ClassicalField.polyBound_const.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] (c : F) :
  PhyslibColdAtoms.ClassicalField.PolyBound fun x => c
```

### `PhyslibColdAtoms.ClassicalField.polyBound_zero`

```lean
theorem PhyslibColdAtoms.ClassicalField.polyBound_zero.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] : PhyslibColdAtoms.ClassicalField.PolyBound 0
```

### `PhyslibColdAtoms.ClassicalField.PolyBound.add`

```lean
theorem PhyslibColdAtoms.ClassicalField.PolyBound.add.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : E → F}
  (hf : PhyslibColdAtoms.ClassicalField.PolyBound f)
  (hg : PhyslibColdAtoms.ClassicalField.PolyBound g) :
  PhyslibColdAtoms.ClassicalField.PolyBound fun x => f x + g x
```

Hypotheses:

- `hf : PhyslibColdAtoms.ClassicalField.PolyBound f`
- `hg : PhyslibColdAtoms.ClassicalField.PolyBound g`

### `PhyslibColdAtoms.ClassicalField.PolyBound.neg`

```lean
theorem PhyslibColdAtoms.ClassicalField.PolyBound.neg.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {f : E → F}
  (hf : PhyslibColdAtoms.ClassicalField.PolyBound f) :
  PhyslibColdAtoms.ClassicalField.PolyBound fun x => -f x
```

Hypotheses:

- `hf : PhyslibColdAtoms.ClassicalField.PolyBound f`

### `PhyslibColdAtoms.ClassicalField.PolyBound.sub`

```lean
theorem PhyslibColdAtoms.ClassicalField.PolyBound.sub.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : E → F}
  (hf : PhyslibColdAtoms.ClassicalField.PolyBound f)
  (hg : PhyslibColdAtoms.ClassicalField.PolyBound g) :
  PhyslibColdAtoms.ClassicalField.PolyBound fun x => f x - g x
```

Hypotheses:

- `hf : PhyslibColdAtoms.ClassicalField.PolyBound f`
- `hg : PhyslibColdAtoms.ClassicalField.PolyBound g`

### `PhyslibColdAtoms.ClassicalField.PolyBound.norm`

```lean
theorem PhyslibColdAtoms.ClassicalField.PolyBound.norm.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {f : E → F}
  (hf : PhyslibColdAtoms.ClassicalField.PolyBound f) :
  PhyslibColdAtoms.ClassicalField.PolyBound fun x => ‖f x‖
```

Hypotheses:

- `hf : PhyslibColdAtoms.ClassicalField.PolyBound f`

### `PhyslibColdAtoms.ClassicalField.PolyBound.of_mul_le`

Products of any kind: it is enough that the norm is at most the product of the norms.

```lean
theorem PhyslibColdAtoms.ClassicalField.PolyBound.of_mul_le.{u_1, u_2, u_3, u_4} {E : Type u_1}
  {F : Type u_2} {G : Type u_3} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  {H : Type u_4} [NormedAddCommGroup H] {f : E → F} {g : E → G} {p : E → H}
  (hf : PhyslibColdAtoms.ClassicalField.PolyBound f)
  (hg : PhyslibColdAtoms.ClassicalField.PolyBound g) (h : ∀ (x : E), ‖p x‖ ≤ ‖f x‖ * ‖g x‖) :
  PhyslibColdAtoms.ClassicalField.PolyBound p
```

Hypotheses:

- `hf : PhyslibColdAtoms.ClassicalField.PolyBound f`
- `hg : PhyslibColdAtoms.ClassicalField.PolyBound g`
- `h : ∀ (x : E), ‖p x‖ ≤ ‖f x‖ * ‖g x‖`

### `PhyslibColdAtoms.ClassicalField.PolyBound.mul`

```lean
theorem PhyslibColdAtoms.ClassicalField.PolyBound.mul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  {f g : E → ℝ} (hf : PhyslibColdAtoms.ClassicalField.PolyBound f)
  (hg : PhyslibColdAtoms.ClassicalField.PolyBound g) :
  PhyslibColdAtoms.ClassicalField.PolyBound fun x => f x * g x
```

Hypotheses:

- `hf : PhyslibColdAtoms.ClassicalField.PolyBound f`
- `hg : PhyslibColdAtoms.ClassicalField.PolyBound g`

### `PhyslibColdAtoms.ClassicalField.PolyBound.sum`

```lean
theorem PhyslibColdAtoms.ClassicalField.PolyBound.sum.{u_1, u_2, u_4} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] {ι : Type u_4} {f : ι → E → F} (s : Finset ι)
  (hf : ∀ i ∈ s, PhyslibColdAtoms.ClassicalField.PolyBound (f i)) :
  PhyslibColdAtoms.ClassicalField.PolyBound fun x => ∑ i ∈ s, f i x
```

Hypotheses:

- `hf : ∀ i ∈ s, PhyslibColdAtoms.ClassicalField.PolyBound (f i)`

### `PhyslibColdAtoms.ClassicalField.PolyBound.pow`

```lean
theorem PhyslibColdAtoms.ClassicalField.PolyBound.pow.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  {f : E → ℝ} (hf : PhyslibColdAtoms.ClassicalField.PolyBound f) (n : ℕ) :
  PhyslibColdAtoms.ClassicalField.PolyBound fun x => f x ^ n
```

Hypotheses:

- `hf : PhyslibColdAtoms.ClassicalField.PolyBound f`

### `PhyslibColdAtoms.ClassicalField.PolyBound.smul`

```lean
theorem PhyslibColdAtoms.ClassicalField.PolyBound.smul.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} {g : E → F}
  (hf : PhyslibColdAtoms.ClassicalField.PolyBound f)
  (hg : PhyslibColdAtoms.ClassicalField.PolyBound g) :
  PhyslibColdAtoms.ClassicalField.PolyBound fun x => f x • g x
```

Hypotheses:

- `hf : PhyslibColdAtoms.ClassicalField.PolyBound f`
- `hg : PhyslibColdAtoms.ClassicalField.PolyBound g`

### `PhyslibColdAtoms.ClassicalField.PolyBound.clm_apply`

```lean
theorem PhyslibColdAtoms.ClassicalField.PolyBound.clm_apply.{u_1, u_2, u_3} {E : Type u_1} {F : Type u_2}
  {G : Type u_3} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ F] [NormedSpace ℝ G] {f : E → F →L[ℝ] G} {g : E → F}
  (hf : PhyslibColdAtoms.ClassicalField.PolyBound f)
  (hg : PhyslibColdAtoms.ClassicalField.PolyBound g) :
  PhyslibColdAtoms.ClassicalField.PolyBound fun x => (f x) (g x)
```

Hypotheses:

- `hf : PhyslibColdAtoms.ClassicalField.PolyBound f`
- `hg : PhyslibColdAtoms.ClassicalField.PolyBound g`

### `PhyslibColdAtoms.ClassicalField.polyBound_of_temperate`

```lean
theorem PhyslibColdAtoms.ClassicalField.polyBound_of_temperate.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F] {f : E → F}
  (hf : Function.HasTemperateGrowth f) : PhyslibColdAtoms.ClassicalField.PolyBound f
```

Hypotheses:

- `hf : Function.HasTemperateGrowth f`

### `PhyslibColdAtoms.ClassicalField.temperate_fderiv`

```lean
theorem PhyslibColdAtoms.ClassicalField.temperate_fderiv.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F] {f : E → F}
  (hf : Function.HasTemperateGrowth f) : Function.HasTemperateGrowth (fderiv ℝ f)
```

Hypotheses:

- `hf : Function.HasTemperateGrowth f`

### `PhyslibColdAtoms.ClassicalField.polyBound_fderiv`

```lean
theorem PhyslibColdAtoms.ClassicalField.polyBound_fderiv.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F] {f : E → F}
  (hf : Function.HasTemperateGrowth f) : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f)
```

Hypotheses:

- `hf : Function.HasTemperateGrowth f`

### `PhyslibColdAtoms.ClassicalField.differentiable_of_temperate`

```lean
theorem PhyslibColdAtoms.ClassicalField.differentiable_of_temperate.{u_1, u_2} {E : Type u_1} {F : Type u_2}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F] {f : E → F}
  (hf : Function.HasTemperateGrowth f) : Differentiable ℝ f
```

Hypotheses:

- `hf : Function.HasTemperateGrowth f`

## B. Derivatives along a vector field

### `PhyslibColdAtoms.ClassicalField.along`

`Xf`, the derivative of `f` along the vector field `X`.

```lean
def PhyslibColdAtoms.ClassicalField.along.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (X : E → E) (f : E → ℝ) (x : E) : ℝ
```

Definition:

```lean
noncomputable def along (X : E → E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x (X x)
```

### `PhyslibColdAtoms.ClassicalField.divergence`

`div X`, the trace of the derivative of `X`.

```lean
def PhyslibColdAtoms.ClassicalField.divergence.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (X : E → E) (x : E) : ℝ
```

Definition:

```lean
noncomputable def divergence (X : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)
```

### `PhyslibColdAtoms.ClassicalField.along_mul`

```lean
theorem PhyslibColdAtoms.ClassicalField.along_mul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
  (hg : DifferentiableAt ℝ g x) :
  PhyslibColdAtoms.ClassicalField.along X (fun y => f y * g y) x =
    PhyslibColdAtoms.ClassicalField.along X f x * g x +
      f x * PhyslibColdAtoms.ClassicalField.along X g x
```

Hypotheses:

- `hf : DifferentiableAt ℝ f x`
- `hg : DifferentiableAt ℝ g x`

### `PhyslibColdAtoms.ClassicalField.along_add`

```lean
theorem PhyslibColdAtoms.ClassicalField.along_add.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
  (hg : DifferentiableAt ℝ g x) :
  PhyslibColdAtoms.ClassicalField.along X (fun y => f y + g y) x =
    PhyslibColdAtoms.ClassicalField.along X f x + PhyslibColdAtoms.ClassicalField.along X g x
```

Hypotheses:

- `hf : DifferentiableAt ℝ f x`
- `hg : DifferentiableAt ℝ g x`

### `PhyslibColdAtoms.ClassicalField.along_sub_const`

```lean
theorem PhyslibColdAtoms.ClassicalField.along_sub_const.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {f : E → ℝ} {x : E} (c : ℝ) :
  PhyslibColdAtoms.ClassicalField.along X (fun y => f y - c) x =
    PhyslibColdAtoms.ClassicalField.along X f x
```

### `PhyslibColdAtoms.ClassicalField.along_const`

```lean
theorem PhyslibColdAtoms.ClassicalField.along_const.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {x : E} (c : ℝ) :
  PhyslibColdAtoms.ClassicalField.along X (fun x => c) x = 0
```

### `PhyslibColdAtoms.ClassicalField.along_exp_neg`

```lean
theorem PhyslibColdAtoms.ClassicalField.along_exp_neg.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {x : E} {U : E → ℝ} (hU : DifferentiableAt ℝ U x) :
  PhyslibColdAtoms.ClassicalField.along X (fun y => Real.exp (-U y)) x =
    -PhyslibColdAtoms.ClassicalField.along X U x * Real.exp (-U x)
```

Hypotheses:

- `hU : DifferentiableAt ℝ U x`

### `PhyslibColdAtoms.ClassicalField.along_const_mul`

```lean
theorem PhyslibColdAtoms.ClassicalField.along_const_mul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {f : E → ℝ} {x : E} (c : ℝ) (hf : DifferentiableAt ℝ f x) :
  PhyslibColdAtoms.ClassicalField.along X (fun y => c * f y) x =
    c * PhyslibColdAtoms.ClassicalField.along X f x
```

Hypotheses:

- `hf : DifferentiableAt ℝ f x`

### `PhyslibColdAtoms.ClassicalField.divergence_const`

```lean
theorem PhyslibColdAtoms.ClassicalField.divergence_const.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {x : E} (v : E) : PhyslibColdAtoms.ClassicalField.divergence (fun x => v) x = 0
```

### `PhyslibColdAtoms.ClassicalField.divergence_clm`

A linear field has the trace of its matrix as divergence.

```lean
theorem PhyslibColdAtoms.ClassicalField.divergence_clm.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {x : E} (L : E →L[ℝ] E) :
  PhyslibColdAtoms.ClassicalField.divergence (fun y => L y) x = (LinearMap.trace ℝ E) ↑L
```

### `PhyslibColdAtoms.ClassicalField.polyBound_along`

```lean
theorem PhyslibColdAtoms.ClassicalField.polyBound_along.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {f : E → ℝ} (hX : PhyslibColdAtoms.ClassicalField.PolyBound X)
  (hf : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f)) :
  PhyslibColdAtoms.ClassicalField.PolyBound (PhyslibColdAtoms.ClassicalField.along X f)
```

Hypotheses:

- `hX : PhyslibColdAtoms.ClassicalField.PolyBound X`
- `hf : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f)`

### `PhyslibColdAtoms.ClassicalField.temperate_along`

```lean
theorem PhyslibColdAtoms.ClassicalField.temperate_along.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {f : E → ℝ} (hX : Function.HasTemperateGrowth X)
  (hf : Function.HasTemperateGrowth f) :
  Function.HasTemperateGrowth (PhyslibColdAtoms.ClassicalField.along X f)
```

Hypotheses:

- `hX : Function.HasTemperateGrowth X`
- `hf : Function.HasTemperateGrowth f`

### `PhyslibColdAtoms.ClassicalField.divergence_eq_sum`

The trace in coordinates.

```lean
theorem PhyslibColdAtoms.ClassicalField.divergence_eq_sum.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {κ : Type u_2} [Fintype κ] (b : Module.Basis κ ℝ E) (X : E → E) (x : E) :
  PhyslibColdAtoms.ClassicalField.divergence X x = ∑ i, (b.coord i) ((fderiv ℝ X x) (b i))
```

### `PhyslibColdAtoms.ClassicalField.divergence_add`

```lean
theorem PhyslibColdAtoms.ClassicalField.divergence_add.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {x : E} {Y : E → E} (hX : DifferentiableAt ℝ X x)
  (hY : DifferentiableAt ℝ Y x) :
  PhyslibColdAtoms.ClassicalField.divergence (fun y => X y + Y y) x =
    PhyslibColdAtoms.ClassicalField.divergence X x + PhyslibColdAtoms.ClassicalField.divergence Y x
```

Hypotheses:

- `hX : DifferentiableAt ℝ X x`
- `hY : DifferentiableAt ℝ Y x`

### `PhyslibColdAtoms.ClassicalField.divergence_smul`

`div(fX) = f div X + Xf`.

```lean
theorem PhyslibColdAtoms.ClassicalField.divergence_smul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} {f : E → ℝ} {x : E} [FiniteDimensional ℝ E]
  (hf : DifferentiableAt ℝ f x) (hX : DifferentiableAt ℝ X x) :
  PhyslibColdAtoms.ClassicalField.divergence (fun y => f y • X y) x =
    f x * PhyslibColdAtoms.ClassicalField.divergence X x +
      PhyslibColdAtoms.ClassicalField.along X f x
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `hf : DifferentiableAt ℝ f x`
- `hX : DifferentiableAt ℝ X x`

### `PhyslibColdAtoms.ClassicalField.polyBound_divergence`

```lean
theorem PhyslibColdAtoms.ClassicalField.polyBound_divergence.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : E → E} [FiniteDimensional ℝ E] (hX : Function.HasTemperateGrowth X) :
  PhyslibColdAtoms.ClassicalField.PolyBound (PhyslibColdAtoms.ClassicalField.divergence X)
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `hX : Function.HasTemperateGrowth X`

## C. Energies that confine

### `PhyslibColdAtoms.ClassicalField.Confined`

The energy in units of `kT` is smooth, grows at most like a power together with its derivatives,
and is at least `a‖x‖² - b` with `a > 0`.

```lean
structure PhyslibColdAtoms.ClassicalField.Confined.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] (U : E → ℝ) : Prop
```

Definition:

```lean
structure Confined (U : E → ℝ) : Prop where
  growth : U.HasTemperateGrowth
  coercive : ∃ a > 0, ∃ b, ∀ x, a * ‖x‖ ^ 2 - b ≤ U x
```

### `PhyslibColdAtoms.ClassicalField.Confined.differentiable`

```lean
theorem PhyslibColdAtoms.ClassicalField.Confined.differentiable.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U : E → ℝ} (hU : PhyslibColdAtoms.ClassicalField.Confined U) :
  Differentiable ℝ U
```

Hypotheses:

- `hU : PhyslibColdAtoms.ClassicalField.Confined U`

### `PhyslibColdAtoms.ClassicalField.Confined.exp_le`

`e^{-U}` falls off faster than any power.

```lean
theorem PhyslibColdAtoms.ClassicalField.Confined.exp_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U : E → ℝ} (hU : PhyslibColdAtoms.ClassicalField.Confined U) (n : ℕ) :
  ∃ C, 0 ≤ C ∧ ∀ (x : E), Real.exp (-U x) ≤ C * ((1 + ‖x‖) ^ n)⁻¹
```

Hypotheses:

- `hU : PhyslibColdAtoms.ClassicalField.Confined U`

### `PhyslibColdAtoms.ClassicalField.Confined.integrable`

**Every average exists**: functions of at most polynomial growth can be integrated against the
Gibbs weight.

```lean
theorem PhyslibColdAtoms.ClassicalField.Confined.integrable.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U : E → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure] {F : Type u_2} [NormedAddCommGroup F]
  [NormedSpace ℝ F] (hU : PhyslibColdAtoms.ClassicalField.Confined U) {f : E → F}
  (hc : Continuous f) (hf : PhyslibColdAtoms.ClassicalField.PolyBound f) :
  MeasureTheory.Integrable (fun x => Real.exp (-U x) • f x) μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hc : Continuous f`
- `hf : PhyslibColdAtoms.ClassicalField.PolyBound f`

### `PhyslibColdAtoms.ClassicalField.Confined.integrable_mul`

```lean
theorem PhyslibColdAtoms.ClassicalField.Confined.integrable_mul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U : E → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) {f : E → ℝ} (hc : Continuous f)
  (hf : PhyslibColdAtoms.ClassicalField.PolyBound f) :
  MeasureTheory.Integrable (fun x => f x * Real.exp (-U x)) μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hc : Continuous f`
- `hf : PhyslibColdAtoms.ClassicalField.PolyBound f`

### `PhyslibColdAtoms.ClassicalField.Confined.integrable_exp`

```lean
theorem PhyslibColdAtoms.ClassicalField.Confined.integrable_exp.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U : E → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) :
  MeasureTheory.Integrable (fun x => Real.exp (-U x)) μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`

### `PhyslibColdAtoms.ClassicalField.partition`

The partition function `Z = ∫ e^{-U}`.

```lean
def PhyslibColdAtoms.ClassicalField.partition.{u_1} {E : Type u_1} [MeasurableSpace E]
  (μ : MeasureTheory.Measure E) (U : E → ℝ) : ℝ
```

Definition:

```lean
noncomputable def partition (U : E → ℝ) : ℝ := ∫ x, exp (-U x) ∂μ
```

### `PhyslibColdAtoms.ClassicalField.Confined.partition_pos`

```lean
theorem PhyslibColdAtoms.ClassicalField.Confined.partition_pos.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U : E → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) :
  0 < PhyslibColdAtoms.ClassicalField.partition μ U
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`

### `PhyslibColdAtoms.ClassicalField.Confined.eq_zero_of_integral`

A continuous function that is nowhere negative and has average zero is zero.

```lean
theorem PhyslibColdAtoms.ClassicalField.Confined.eq_zero_of_integral.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure]
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) {f : E → ℝ} (hc : Continuous f)
  (hf : PhyslibColdAtoms.ClassicalField.PolyBound f) (h0 : ∀ (x : E), 0 ≤ f x)
  (h : ∫ (x : E), f x * Real.exp (-U x) ∂μ = 0) (x : E) : f x = 0
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hc : Continuous f`
- `hf : PhyslibColdAtoms.ClassicalField.PolyBound f`
- `h0 : ∀ (x : E), 0 ≤ f x`
- `h : ∫ (x : E), f x * Real.exp (-U x) ∂μ = 0`

## D. Integration by parts

### `PhyslibColdAtoms.ClassicalField.integral_divergence`

A field that is integrable together with its derivative has no net divergence.

```lean
theorem PhyslibColdAtoms.ClassicalField.integral_divergence.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure] {V : E → E} (hV : Differentiable ℝ V)
  (h1 : MeasureTheory.Integrable V μ) (h2 : MeasureTheory.Integrable (fderiv ℝ V) μ) :
  ∫ (x : E), PhyslibColdAtoms.ClassicalField.divergence V x ∂μ = 0
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hV : Differentiable ℝ V`
- `h1 : MeasureTheory.Integrable V μ`
- `h2 : MeasureTheory.Integrable (fderiv ℝ V) μ`

### `PhyslibColdAtoms.ClassicalField.integral_along`

**Integration by parts against the Gibbs weight**: `∫ (Xf + f div X - f XU) e^{-U} = 0`.

```lean
theorem PhyslibColdAtoms.ClassicalField.integral_along.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U : E → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure] {X : E → E} {f : E → ℝ}
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hX : Function.HasTemperateGrowth X)
  (hf : ContDiff ℝ 1 f) (hf0 : PhyslibColdAtoms.ClassicalField.PolyBound f)
  (hf1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f)) :
  ∫ (x : E),
      (PhyslibColdAtoms.ClassicalField.along X f x +
            f x * PhyslibColdAtoms.ClassicalField.divergence X x -
          f x * PhyslibColdAtoms.ClassicalField.along X U x) *
        Real.exp (-U x) ∂μ =
    0
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hX : Function.HasTemperateGrowth X`
- `hf : ContDiff ℝ 1 f`
- `hf0 : PhyslibColdAtoms.ClassicalField.PolyBound f`
- `hf1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f)`

### `PhyslibColdAtoms.ClassicalField.integral_along_mul`

`∫ (Xf) g e^{-U} = -∫ f (Xg - g XU) e^{-U}` for a field without divergence.

```lean
theorem PhyslibColdAtoms.ClassicalField.integral_along_mul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {U : E → ℝ} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : MeasureTheory.Measure E} [μ.IsAddHaarMeasure] {X : E → E} {f g : E → ℝ}
  (hU : PhyslibColdAtoms.ClassicalField.Confined U) (hX : Function.HasTemperateGrowth X)
  (hdiv : ∀ (x : E), PhyslibColdAtoms.ClassicalField.divergence X x = 0) (hf : ContDiff ℝ 1 f)
  (hf0 : PhyslibColdAtoms.ClassicalField.PolyBound f)
  (hf1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f)) (hg : ContDiff ℝ 1 g)
  (hg0 : PhyslibColdAtoms.ClassicalField.PolyBound g)
  (hg1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ g)) :
  ∫ (x : E), PhyslibColdAtoms.ClassicalField.along X f x * g x * Real.exp (-U x) ∂μ =
    -∫ (x : E),
        f x *
            (PhyslibColdAtoms.ClassicalField.along X g x -
              g x * PhyslibColdAtoms.ClassicalField.along X U x) *
          Real.exp (-U x) ∂μ
```

Hypotheses:

- `[FiniteDimensional ℝ E]`
- `[BorelSpace E]`
- `[μ.IsAddHaarMeasure]`
- `hU : PhyslibColdAtoms.ClassicalField.Confined U`
- `hX : Function.HasTemperateGrowth X`
- `hdiv : ∀ (x : E), PhyslibColdAtoms.ClassicalField.divergence X x = 0`
- `hf : ContDiff ℝ 1 f`
- `hf0 : PhyslibColdAtoms.ClassicalField.PolyBound f`
- `hf1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ f)`
- `hg : ContDiff ℝ 1 g`
- `hg0 : PhyslibColdAtoms.ClassicalField.PolyBound g`
- `hg1 : PhyslibColdAtoms.ClassicalField.PolyBound (fderiv ℝ g)`
