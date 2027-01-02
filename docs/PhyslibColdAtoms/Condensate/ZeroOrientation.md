# Winding around a simple zero

Module `PhyslibColdAtoms.Condensate.ZeroOrientation`, source [`PhyslibColdAtoms/Condensate/ZeroOrientation.lean`](../../../PhyslibColdAtoms/Condensate/ZeroOrientation.lean).

## Overview

Follow a closed loop of four arcs in the displacement plane, once
anticlockwise around zero. An invertible real linear map preserves this
winding if its determinant is positive, and reverses it if negative.
In the first case the image vector makes an acute angle with a fixed
complex multiple of the original one. In the second, use a fixed multiple
of its conjugate. The quotient of two such fields has a continuous
principal argument, so the added phase changes telescope.

The same comparison works for the true field if the linearisation error
along the loop is strictly smaller than the modulus of the linear term.
At a simple zero differentiability ensures this estimate on a sufficiently
small punctured neighbourhood. The winding is then the sign of the spatial
Jacobian determinant. Under the separate sampling bounds the vertex
winding recovers that sign.

## Key results

* `HasTurns.linear` computes winding under any invertible linear map.
* `HasTurns.of_remainder` transfers it to a field on the boundary.
* `local_remainder` and `isolated` supply a neighbourhood from the derivative.
* `sampled_orientation` connects the result to the noisy four-vertex rule.
* `three_zeros` and `three_winding` give a loop with charge one around three simple zeros.

### `PhyslibColdAtoms.ZeroMotion.HasTurns`

The four arcs have continuous lifts with the specified total change
of phase in turns. The `LiftedFace` condition includes closure and nonvanishing.

```lean
def PhyslibColdAtoms.ZeroMotion.HasTurns (ψ : Fin 4 → ℝ → ℂ) (h : Fin 4 → ℝ) (n : ℝ) : Prop
```

Definition:

```lean
def HasTurns (ψ : Fin 4 → ℝ → ℂ) (h : Fin 4 → ℝ) (n : ℝ) : Prop :=
  ∃ p φ, LiftedFace ψ p h φ ∧ liftedTurns φ h = n
```

### `PhyslibColdAtoms.ZeroMotion.HasTurns.value`

Any other choice of continuous lifts gives the same total.

```lean
theorem PhyslibColdAtoms.ZeroMotion.HasTurns.value {ψ : Fin 4 → ℝ → ℂ} {h p : Fin 4 → ℝ} {φ : Fin 4 → ℝ → ℝ}
  {n : ℝ} (A : PhyslibColdAtoms.ZeroMotion.HasTurns ψ h n)
  (B : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ) :
  PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns φ h = n
```

Hypotheses:

- `A : PhyslibColdAtoms.ZeroMotion.HasTurns ψ h n`
- `B : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace ψ p h φ`

### `PhyslibColdAtoms.ZeroMotion.HasTurns.scale`

A fixed nonzero complex multiplier changes no winding.

```lean
theorem PhyslibColdAtoms.ZeroMotion.HasTurns.scale {ψ : Fin 4 → ℝ → ℂ} {h : Fin 4 → ℝ} {n : ℝ}
  (A : PhyslibColdAtoms.ZeroMotion.HasTurns ψ h n) {c : ℂ} (hc : c ≠ 0) :
  PhyslibColdAtoms.ZeroMotion.HasTurns (fun i x => c * ψ i x) h n
```

Hypotheses:

- `A : PhyslibColdAtoms.ZeroMotion.HasTurns ψ h n`
- `hc : c ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.HasTurns.conjugate`

Conjugation negates the number of turns.

```lean
theorem PhyslibColdAtoms.ZeroMotion.HasTurns.conjugate {ψ : Fin 4 → ℝ → ℂ} {h : Fin 4 → ℝ} {n : ℝ}
  (A : PhyslibColdAtoms.ZeroMotion.HasTurns ψ h n) :
  PhyslibColdAtoms.ZeroMotion.HasTurns (fun i x => (starRingEnd ℂ) (ψ i x)) h (-n)
```

Hypotheses:

- `A : PhyslibColdAtoms.ZeroMotion.HasTurns ψ h n`

### `PhyslibColdAtoms.ZeroMotion.HasTurns.of_remainder`

If the change in the field is strictly smaller than its original
modulus pointwise along the boundary, the changed field has the same turns.

```lean
theorem PhyslibColdAtoms.ZeroMotion.HasTurns.of_remainder {ψ χ : Fin 4 → ℝ → ℂ} {h : Fin 4 → ℝ} {n : ℝ}
  (A : PhyslibColdAtoms.ZeroMotion.HasTurns ψ h n)
  (hc : ∀ (i : Fin 4), ContinuousOn (χ i) (Set.Icc 0 (h i)))
  (hj : ∀ (i : Fin 4), χ i (h i) = χ (i + 1) 0)
  (hd : ∀ (i : Fin 4), ∀ x ∈ Set.Icc 0 (h i), ‖χ i x - ψ i x‖ < ‖ψ i x‖) :
  PhyslibColdAtoms.ZeroMotion.HasTurns χ h n
```

Hypotheses:

- `A : PhyslibColdAtoms.ZeroMotion.HasTurns ψ h n`
- `hc : ∀ (i : Fin 4), ContinuousOn (χ i) (Set.Icc 0 (h i))`
- `hj : ∀ (i : Fin 4), χ i (h i) = χ (i + 1) 0`
- `hd : ∀ (i : Fin 4), ∀ x ∈ Set.Icc 0 (h i), ‖χ i x - ψ i x‖ < ‖ψ i x‖`

### `PhyslibColdAtoms.ZeroMotion.linearValue`

Apply a real linear map to a complex displacement, returning the image
again in complex notation.

```lean
def PhyslibColdAtoms.ZeroMotion.linearValue
  (J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane) (z : ℂ) : ℂ
```

Definition:

```lean
def linearValue (J : Plane →L[ℝ] Plane) (z : ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm (J (Complex.equivRealProdCLM z))
```

### `PhyslibColdAtoms.ZeroMotion.HasTurns.linear`

An invertible linear map preserves or reverses the winding of any
nonvanishing loop, according to the sign of its determinant.

```lean
theorem PhyslibColdAtoms.ZeroMotion.HasTurns.linear {ψ : Fin 4 → ℝ → ℂ} {h : Fin 4 → ℝ} {n : ℝ}
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  (A : PhyslibColdAtoms.ZeroMotion.HasTurns ψ h n)
  (hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) :
  PhyslibColdAtoms.ZeroMotion.HasTurns
    (fun i x => PhyslibColdAtoms.ZeroMotion.linearValue J (ψ i x)) h
    ((PhyslibColdAtoms.ZeroMotion.jacobian J).sign * n)
```

Hypotheses:

- `A : PhyslibColdAtoms.ZeroMotion.HasTurns ψ h n`
- `hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.unitLoop`

A reference loop traversing the unit circle exactly once anticlockwise.

```lean
def PhyslibColdAtoms.ZeroMotion.unitLoop (i : Fin 4) (x : ℝ) : ℂ
```

Definition:

```lean
def unitLoop (i : Fin 4) (x : ℝ) : ℂ := phase ((i.val + x) / 4)
```

### `PhyslibColdAtoms.ZeroMotion.circle_turns`

The four quarters of the circle, all scaled by a positive radius.

```lean
theorem PhyslibColdAtoms.ZeroMotion.circle_turns {r : ℝ} (hr : 0 < r) :
  PhyslibColdAtoms.ZeroMotion.HasTurns (fun i x => ↑r * PhyslibColdAtoms.ZeroMotion.unitLoop i x)
    (fun x => 1) 1
```

Hypotheses:

- `hr : 0 < r`

### `PhyslibColdAtoms.ZeroMotion.linear_circle`

The image of a positively oriented circle about zero winds exactly
once with the sign of the spatial determinant.

```lean
theorem PhyslibColdAtoms.ZeroMotion.linear_circle
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  (hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) {r : ℝ} (hr : 0 < r) :
  PhyslibColdAtoms.ZeroMotion.HasTurns
    (fun i x =>
      PhyslibColdAtoms.ZeroMotion.linearValue J (↑r * PhyslibColdAtoms.ZeroMotion.unitLoop i x))
    (fun x => 1) (PhyslibColdAtoms.ZeroMotion.jacobian J).sign
```

Hypotheses:

- `hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`
- `hr : 0 < r`

### `PhyslibColdAtoms.ZeroMotion.SmallRemainder`

The complex linearisation error at `y` is strictly smaller than the
modulus of the linear term about a zero at `x`.

```lean
def PhyslibColdAtoms.ZeroMotion.SmallRemainder
  (f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane)
  (J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane)
  (x y : PhyslibColdAtoms.ZeroMotion.Plane) : Prop
```

Definition:

```lean
def SmallRemainder (f : Plane → Plane) (J : Plane →L[ℝ] Plane) (x y : Plane) : Prop :=
  ‖Complex.equivRealProdCLM.symm (f y) - Complex.equivRealProdCLM.symm (J (y - x))‖ <
    ‖Complex.equivRealProdCLM.symm (J (y - x))‖
```

### `PhyslibColdAtoms.ZeroMotion.local_remainder`

Differentiability at a simple zero gives a uniform radius within which
the linear term dominates the error in every nonzero direction.

```lean
theorem PhyslibColdAtoms.ZeroMotion.local_remainder
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {x : PhyslibColdAtoms.ZeroMotion.Plane} (h0 : f x = 0) (hd : HasFDerivAt f J x)
  (hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) :
  ∃ «δ» > 0,
    ∀ (y : PhyslibColdAtoms.ZeroMotion.Plane),
      dist y x < «δ» → y ≠ x → PhyslibColdAtoms.ZeroMotion.SmallRemainder f J x y
```

Hypotheses:

- `h0 : f x = 0`
- `hd : HasFDerivAt f J x`
- `hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.isolated`

A simple zero is isolated. The strict remainder comparison is needed
throughout this punctured neighbourhood, not just at the sampled vertices.

```lean
theorem PhyslibColdAtoms.ZeroMotion.isolated
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {x : PhyslibColdAtoms.ZeroMotion.Plane} (h0 : f x = 0) (hd : HasFDerivAt f J x)
  (hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) :
  ∃ «δ» > 0, ∀ (y : PhyslibColdAtoms.ZeroMotion.Plane), dist y x < «δ» → (f y = 0 ↔ y = x)
```

Hypotheses:

- `h0 : f x = 0`
- `hd : HasFDerivAt f J x`
- `hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.boundaryField`

Evaluate a planar field around `x`, using complex displacements for the
four arcs. This is the complex field whose phases can be sampled.

```lean
def PhyslibColdAtoms.ZeroMotion.boundaryField
  (f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane)
  (x : PhyslibColdAtoms.ZeroMotion.Plane) (ψ : Fin 4 → ℝ → ℂ) (i : Fin 4) (u : ℝ) : ℂ
```

Definition:

```lean
def boundaryField (f : Plane → Plane) (x : Plane) (ψ : Fin 4 → ℝ → ℂ)
    (i : Fin 4) (u : ℝ) : ℂ :=
  Complex.equivRealProdCLM.symm (f (x + Complex.equivRealProdCLM (ψ i u)))
```

### `PhyslibColdAtoms.ZeroMotion.boundary_orientation`

On a positively oriented loop about a zero, the strict remainder
comparison along the entire boundary transfers the linear winding.
The boundary values of the field must be continuous on each arc.

```lean
theorem PhyslibColdAtoms.ZeroMotion.boundary_orientation {ψ : Fin 4 → ℝ → ℂ} {h : Fin 4 → ℝ}
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {x : PhyslibColdAtoms.ZeroMotion.Plane} (A : PhyslibColdAtoms.ZeroMotion.HasTurns ψ h 1)
  (hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0)
  (hc :
    ∀ (i : Fin 4),
      ContinuousOn (PhyslibColdAtoms.ZeroMotion.boundaryField f x ψ i) (Set.Icc 0 (h i)))
  (hb :
    ∀ (i : Fin 4),
      ∀ u ∈ Set.Icc 0 (h i),
        PhyslibColdAtoms.ZeroMotion.SmallRemainder f J x (x + Complex.equivRealProdCLM (ψ i u))) :
  PhyslibColdAtoms.ZeroMotion.HasTurns (PhyslibColdAtoms.ZeroMotion.boundaryField f x ψ) h
    (PhyslibColdAtoms.ZeroMotion.jacobian J).sign
```

Hypotheses:

- `A : PhyslibColdAtoms.ZeroMotion.HasTurns ψ h 1`
- `hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`
- `hc : ∀ (i : Fin 4), ContinuousOn (PhyslibColdAtoms.ZeroMotion.boundaryField f x ψ i) (Set.Icc 0 (h i))`
- `hb : ∀ (i : Fin 4), ∀ u ∈ Set.Icc 0 (h i), PhyslibColdAtoms.ZeroMotion.SmallRemainder f J x (x + Complex.equivRealProdCLM (ψ i u))`

### `PhyslibColdAtoms.ZeroMotion.local_orientation`

Every sufficiently small loop of winding one around a simple zero
has image winding equal to the orientation, provided the field is continuous
along the arcs. Differentiability is required only at the zero itself.

```lean
theorem PhyslibColdAtoms.ZeroMotion.local_orientation
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {x : PhyslibColdAtoms.ZeroMotion.Plane} (h0 : f x = 0) (hd : HasFDerivAt f J x)
  (hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) :
  ∃ «δ» > 0,
    ∀ {ψ : Fin 4 → ℝ → ℂ} {h : Fin 4 → ℝ},
      PhyslibColdAtoms.ZeroMotion.HasTurns ψ h 1 →
        (∀ (i : Fin 4), ∀ u ∈ Set.Icc 0 (h i), ‖ψ i u‖ < «δ») →
          (∀ (i : Fin 4),
              ContinuousOn (PhyslibColdAtoms.ZeroMotion.boundaryField f x ψ i) (Set.Icc 0 (h i))) →
            PhyslibColdAtoms.ZeroMotion.HasTurns (PhyslibColdAtoms.ZeroMotion.boundaryField f x ψ) h
              (PhyslibColdAtoms.ZeroMotion.jacobian J).sign
```

Hypotheses:

- `h0 : f x = 0`
- `hd : HasFDerivAt f J x`
- `hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.small_circles`

For a C¹ field near a simple zero, all sufficiently small circles give
the determinant sign without having to assume boundary lifts for the field.

```lean
theorem PhyslibColdAtoms.ZeroMotion.small_circles
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {x : PhyslibColdAtoms.ZeroMotion.Plane} (hc : ContDiffAt ℝ 1 f x) (h0 : f x = 0)
  (hd : HasFDerivAt f J x) (hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) :
  ∃ «δ» > 0,
    ∀ (r : ℝ),
      0 < r →
        r < «δ» →
          PhyslibColdAtoms.ZeroMotion.HasTurns
            (PhyslibColdAtoms.ZeroMotion.boundaryField f x fun i u =>
              ↑r * PhyslibColdAtoms.ZeroMotion.unitLoop i u)
            (fun x => 1) (PhyslibColdAtoms.ZeroMotion.jacobian J).sign
```

Hypotheses:

- `hc : ContDiffAt ℝ 1 f x`
- `h0 : f x = 0`
- `hd : HasFDerivAt f J x`
- `hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.exact_orientation`

A strictly resolved continuous lift on each arc makes the exact
four-vertex winding equal to the determinant sign under the boundary
remainder test. This test alone does not imply uniqueness inside the loop.

```lean
theorem PhyslibColdAtoms.ZeroMotion.exact_orientation {ψ : Fin 4 → ℝ → ℂ} {h p : Fin 4 → ℝ}
  {φ : Fin 4 → ℝ → ℝ}
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {x : PhyslibColdAtoms.ZeroMotion.Plane} (A : PhyslibColdAtoms.ZeroMotion.HasTurns ψ h 1)
  (hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0)
  (hb :
    ∀ (i : Fin 4),
      ∀ u ∈ Set.Icc 0 (h i),
        PhyslibColdAtoms.ZeroMotion.SmallRemainder f J x (x + Complex.equivRealProdCLM (ψ i u)))
  (B :
    PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace
      (PhyslibColdAtoms.ZeroMotion.boundaryField f x ψ) p h φ)
  (hs : ∀ (i : Fin 4), |φ i (h i) - φ i 0| < 1 / 2) :
  PhyslibColdAtoms.Simulation.VortexCell.Regular p ∧
    ↑(PhyslibColdAtoms.Simulation.VortexCell.winding p) =
      (PhyslibColdAtoms.ZeroMotion.jacobian J).sign
```

Hypotheses:

- `A : PhyslibColdAtoms.ZeroMotion.HasTurns ψ h 1`
- `hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`
- `hb : ∀ (i : Fin 4), ∀ u ∈ Set.Icc 0 (h i), PhyslibColdAtoms.ZeroMotion.SmallRemainder f J x (x + Complex.equivRealProdCLM (ψ i u))`
- `B : PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace (PhyslibColdAtoms.ZeroMotion.boundaryField f x ψ) p h φ`
- `hs : ∀ (i : Fin 4), |φ i (h i) - φ i 0| < 1 / 2`

### `PhyslibColdAtoms.ZeroMotion.sampled_orientation`

Near a differentiable simple zero there is a common radius for all
positively oriented loops. Given lifts along such a loop, an edgewise
phase rate bound and vertex error with `R i * h i + 2 * ε < 1/2` guarantee
that the possibly noisy sampled winding recovers the orientation.

```lean
theorem PhyslibColdAtoms.ZeroMotion.sampled_orientation
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {x : PhyslibColdAtoms.ZeroMotion.Plane} (h0 : f x = 0) (hd : HasFDerivAt f J x)
  (hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) :
  ∃ «δ» > 0,
    ∀ {ψ : Fin 4 → ℝ → ℂ} {h p q : Fin 4 → ℝ} {φ ω : Fin 4 → ℝ → ℝ} {R : Fin 4 → ℝ} {ε : ℝ},
      PhyslibColdAtoms.ZeroMotion.HasTurns ψ h 1 →
        (∀ (i : Fin 4), ∀ u ∈ Set.Icc 0 (h i), ‖ψ i u‖ < «δ») →
          PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace
              (PhyslibColdAtoms.ZeroMotion.boundaryField f x ψ) p h φ →
            (∀ (i : Fin 4),
                ∀ u ∈ Set.Icc 0 (h i), HasDerivWithinAt (φ i) (ω i u) (Set.Icc 0 (h i)) u) →
              (∀ (i : Fin 4), ∀ u ∈ Set.Ico 0 (h i), |ω i u| ≤ R i) →
                (∀ (i : Fin 4), |PhyslibColdAtoms.Simulation.VortexCell.step (p i) (q i)| ≤ ε) →
                  (∀ (i : Fin 4), R i * h i + 2 * ε < 1 / 2) →
                    PhyslibColdAtoms.Simulation.VortexCell.Regular q ∧
                      ↑(PhyslibColdAtoms.Simulation.VortexCell.winding q) =
                        (PhyslibColdAtoms.ZeroMotion.jacobian J).sign
```

Hypotheses:

- `h0 : f x = 0`
- `hd : HasFDerivAt f J x`
- `hJ : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.threeField`

This polynomial agrees with the identity on the unit circle. Inside
there is a negative zero between two positive ones.

```lean
def PhyslibColdAtoms.ZeroMotion.threeField (p : PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def threeField (p : Plane) : Plane :=
  (p.1 * ((4/3) * (p.1^2 + p.2^2) - 1/3), p.2)
```

### `PhyslibColdAtoms.ZeroMotion.three_zeros`

All three zeros lie strictly inside the unit circle.

```lean
theorem PhyslibColdAtoms.ZeroMotion.three_zeros (p : PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.ZeroMotion.threeField p = 0 ↔ p = 0 ∨ p = (1 / 2, 0) ∨ p = (-(1 / 2), 0)
```

### `PhyslibColdAtoms.ZeroMotion.three_jacobian`

The determinant along the horizontal axis is negative at zero and
positive at both outer roots.

```lean
theorem PhyslibColdAtoms.ZeroMotion.three_jacobian (u : ℝ) :
  PhyslibColdAtoms.ZeroMotion.jacobian (fderiv ℝ PhyslibColdAtoms.ZeroMotion.threeField (u, 0)) =
    4 * u ^ 2 - 1 / 3
```

### `PhyslibColdAtoms.ZeroMotion.three_winding`

A loop with three enclosed zeros gives one turn, even with vertex
errors up to a tenth of a turn. Counting turns does not count the zeros.

```lean
theorem PhyslibColdAtoms.ZeroMotion.three_winding :
  have p := fun i => ↑↑i / 4;
  have φ := fun i u => (↑↑i + u) / 4;
  PhyslibColdAtoms.Simulation.VortexSampling.LiftedFace
      (PhyslibColdAtoms.ZeroMotion.boundaryField PhyslibColdAtoms.ZeroMotion.threeField 0
        PhyslibColdAtoms.ZeroMotion.unitLoop)
      p (fun x => 1) φ ∧
    (PhyslibColdAtoms.Simulation.VortexSampling.liftedTurns φ fun x => 1) = 1 ∧
      ∀ (q : Fin 4 → ℝ),
        (∀ (i : Fin 4), |PhyslibColdAtoms.Simulation.VortexCell.step (p i) (q i)| ≤ 1 / 10) →
          PhyslibColdAtoms.Simulation.VortexCell.Regular q ∧
            PhyslibColdAtoms.Simulation.VortexCell.winding q = 1
```

### `PhyslibColdAtoms.ZeroMotion.three_radius`

The three-zero example on a circle of arbitrary positive radius.
The horizontal component is scaled by a constant on the circle. Its
sign changes at radius one half, where two zeros lie on the boundary.

```lean
theorem PhyslibColdAtoms.ZeroMotion.three_radius {r : ℝ} (hr : 0 < r) (avoid : r ≠ 1 / 2) :
  PhyslibColdAtoms.ZeroMotion.HasTurns
    (PhyslibColdAtoms.ZeroMotion.boundaryField PhyslibColdAtoms.ZeroMotion.threeField 0 fun i x =>
      ↑r * PhyslibColdAtoms.ZeroMotion.unitLoop i x)
    (fun x => 1) (4 * r ^ 2 - 1).sign
```

Hypotheses:

- `hr : 0 < r`
- `avoid : r ≠ 1 / 2`
