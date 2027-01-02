# Observing the orientation of a simple zero

Module `PhyslibColdAtoms.Condensate.ZeroObservation`, source [`PhyslibColdAtoms/Condensate/ZeroObservation.lean`](../../../PhyslibColdAtoms/Condensate/ZeroObservation.lean).

## Overview

A field and its complex conjugate have identical densities everywhere in a
single image. All spatial derivatives of the density agree. At a simple zero,
the two spatial Jacobian determinants have opposite signs, so even complete
knowledge of that density cannot distinguish the orientations.

A controlled comparison adds information. Suppose a prescribed change
`-b R J eₓ` of the partial time derivative acts at a simple zero with spatial
derivative `J`. Multiply the transverse velocity change by the signed parameter
`b`. Its sign gives the orientation when `b` is nonzero. This remains valid
for a measured change whose absolute value exceeds the bound on its error.

The orientation here is the sign of the determinant. Relating it to a
sampled phase winding and bounding errors in measured instantaneous velocities
require separate arguments.

## Key results

* `conjugate_density`, `conjugate_derivatives` and `conjugate_orientation`
  show precisely what changes under conjugation.
* `no_density_rule` rules out a single-image classifier on any class containing
  a conjugate pair with a simple zero.
* `Motion.measured_orientation` gives a sufficient margin for identification
  using a controlled change. `overlapping_responses` gives an ambiguous example.

### `PhyslibColdAtoms.ZeroMotion.conjugation`

Complex conjugation in real coordinates.

```lean
def PhyslibColdAtoms.ZeroMotion.conjugation :
  PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane
```

Definition:

```lean
def conjugation : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
```

### `PhyslibColdAtoms.ZeroMotion.conjugate_density`

The complete density image is unchanged by complex conjugation.

```lean
theorem PhyslibColdAtoms.ZeroMotion.conjugate_density
  (f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.ZeroMotion.density (⇑PhyslibColdAtoms.ZeroMotion.conjugation ∘ f) =
    PhyslibColdAtoms.ZeroMotion.density f
```

### `PhyslibColdAtoms.ZeroMotion.conjugate_derivatives`

All iterated spatial derivatives of the density are unchanged, at
every order at which they exist.

```lean
theorem PhyslibColdAtoms.ZeroMotion.conjugate_derivatives
  (f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane) (n : ℕ) :
  iteratedFDeriv ℝ n
      (PhyslibColdAtoms.ZeroMotion.density (⇑PhyslibColdAtoms.ZeroMotion.conjugation ∘ f)) =
    iteratedFDeriv ℝ n (PhyslibColdAtoms.ZeroMotion.density f)
```

### `PhyslibColdAtoms.ZeroMotion.conjugate_det`

Conjugating the field reverses the signed area of the derivative columns.

```lean
theorem PhyslibColdAtoms.ZeroMotion.conjugate_det
  (J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane) :
  PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.conjugation ∘SL J) =
    -PhyslibColdAtoms.ZeroMotion.jacobian J
```

### `PhyslibColdAtoms.ZeroMotion.conjugate_orientation`

At the same zero of the conjugate field both the derivative and its
orientation follow by the chain rule. The two signs differ at a simple zero.

```lean
theorem PhyslibColdAtoms.ZeroMotion.conjugate_orientation
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {x : PhyslibColdAtoms.ZeroMotion.Plane}
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} (h0 : f x = 0)
  (hd : HasFDerivAt f J x) :
  (⇑PhyslibColdAtoms.ZeroMotion.conjugation ∘ f) x = 0 ∧
    HasFDerivAt (⇑PhyslibColdAtoms.ZeroMotion.conjugation ∘ f)
        (PhyslibColdAtoms.ZeroMotion.conjugation ∘SL J) x ∧
      (PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.conjugation ∘SL J)).sign =
        -(PhyslibColdAtoms.ZeroMotion.jacobian J).sign
```

Hypotheses:

- `h0 : f x = 0`
- `hd : HasFDerivAt f J x`

### `PhyslibColdAtoms.ZeroMotion.Identifies`

A single-image rule is given the whole density and the exact location
of the zero. It must return the sign of the determinant at every simple zero
of every field in the specified class.

```lean
def PhyslibColdAtoms.ZeroMotion.Identifies
  (S : Set (PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane))
  (rule : (PhyslibColdAtoms.ZeroMotion.Plane → ℝ) → PhyslibColdAtoms.ZeroMotion.Plane → ℝ) : Prop
```

Definition:

```lean
def Identifies (S : Set (Plane → Plane)) (rule : (Plane → ℝ) → Plane → ℝ) : Prop :=
  ∀ g ∈ S, ∀ p L, g p = 0 → HasFDerivAt g L p → jacobian L ≠ 0 →
    rule (density g) p = Real.sign (jacobian L)
```

### `PhyslibColdAtoms.ZeroMotion.no_density_rule`

On any class containing both a field with a simple zero and its conjugate,
no single-image rule identifies all orientations.

```lean
theorem PhyslibColdAtoms.ZeroMotion.no_density_rule
  {f : PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {x : PhyslibColdAtoms.ZeroMotion.Plane}
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {S : Set (PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane)} (hf : f ∈ S)
  (hc : ⇑PhyslibColdAtoms.ZeroMotion.conjugation ∘ f ∈ S) (h0 : f x = 0) (hd : HasFDerivAt f J x)
  (h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) :
  ¬∃ rule, PhyslibColdAtoms.ZeroMotion.Identifies S rule
```

Hypotheses:

- `hf : f ∈ S`
- `hc : ⇑PhyslibColdAtoms.ZeroMotion.conjugation ∘ f ∈ S`
- `h0 : f x = 0`
- `hd : HasFDerivAt f J x`
- `h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.linear_ambiguity`

The impossibility already holds on linear fields through the origin,
as witnessed by the identity and its conjugate.

```lean
theorem PhyslibColdAtoms.ZeroMotion.linear_ambiguity :
  ¬∃ rule, PhyslibColdAtoms.ZeroMotion.Identifies {g | ∃ L, g = ⇑L} rule
```

### `PhyslibColdAtoms.ZeroMotion.response_orientation`

For a calibrated nonzero perturbation the transverse response times
the signed perturbation has the sign of the spatial Jacobian determinant.

```lean
theorem PhyslibColdAtoms.ZeroMotion.response_orientation
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {b : ℝ}
  (h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) (hb : b ≠ 0) :
  (b * (PhyslibColdAtoms.ZeroMotion.response J b).2).sign =
    (PhyslibColdAtoms.ZeroMotion.jacobian J).sign
```

Hypotheses:

- `h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`
- `hb : b ≠ 0`

### `PhyslibColdAtoms.ZeroMotion.orientation_of_margin`

With absolute error at most `ε`, a measured transverse response `y`
whose magnitude exceeds `ε` gives the correct orientation for either
sign of the calibrated perturbation.

```lean
theorem PhyslibColdAtoms.ZeroMotion.orientation_of_margin
  {J : PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane} {b y ε : ℝ}
  (h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0) (hb : b ≠ 0)
  (herr : |y - (PhyslibColdAtoms.ZeroMotion.response J b).2| ≤ ε) (hm : ε < |y|) :
  (b * y).sign = (PhyslibColdAtoms.ZeroMotion.jacobian J).sign
```

Hypotheses:

- `h : PhyslibColdAtoms.ZeroMotion.jacobian J ≠ 0`
- `hb : b ≠ 0`
- `herr : |y - (PhyslibColdAtoms.ZeroMotion.response J b).2| ≤ ε`
- `hm : ε < |y|`

### `PhyslibColdAtoms.ZeroMotion.margin_of_signal`

A true response exceeding twice the error bound guarantees that the
measured magnitude clears the margin for every admissible error.

```lean
theorem PhyslibColdAtoms.ZeroMotion.margin_of_signal {y ε z : ℝ} (herr : |y - z| ≤ ε) (hs : 2 * ε < |z|) :
  ε < |y|
```

Hypotheses:

- `herr : |y - z| ≤ ε`
- `hs : 2 * ε < |z|`

### `PhyslibColdAtoms.ZeroMotion.Motion.measured_orientation`

A controlled comparison of two moving zeros determines orientation if
the measured difference in transverse velocities clears the error margin.
The hypotheses include the perturbation law and a bound on that measurement.

```lean
theorem PhyslibColdAtoms.ZeroMotion.Motion.measured_orientation {b y ε : ℝ}
  {F G : ℝ × PhyslibColdAtoms.ZeroMotion.Plane → PhyslibColdAtoms.ZeroMotion.Plane}
  {r q : ℝ → PhyslibColdAtoms.ZeroMotion.Plane} {t : ℝ}
  {A B : ℝ × PhyslibColdAtoms.ZeroMotion.Plane →L[ℝ] PhyslibColdAtoms.ZeroMotion.Plane}
  {v w : PhyslibColdAtoms.ZeroMotion.Plane} (m : PhyslibColdAtoms.ZeroMotion.Motion F r t A v)
  (n : PhyslibColdAtoms.ZeroMotion.Motion G q t B w)
  (hs : PhyslibColdAtoms.ZeroMotion.spatial B = PhyslibColdAtoms.ZeroMotion.spatial A)
  (h : PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.spatial A) ≠ 0)
  (ht :
    B (1, 0) - A (1, 0) =
      -(b • PhyslibColdAtoms.ZeroMotion.turn ((PhyslibColdAtoms.ZeroMotion.spatial A) (1, 0))))
  (hb : b ≠ 0) (herr : |y - (w - v).2| ≤ ε) (hm : ε < |y|) :
  (b * y).sign = (PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.spatial A)).sign
```

Hypotheses:

- `m : PhyslibColdAtoms.ZeroMotion.Motion F r t A v`
- `n : PhyslibColdAtoms.ZeroMotion.Motion G q t B w`
- `hs : PhyslibColdAtoms.ZeroMotion.spatial B = PhyslibColdAtoms.ZeroMotion.spatial A`
- `h : PhyslibColdAtoms.ZeroMotion.jacobian (PhyslibColdAtoms.ZeroMotion.spatial A) ≠ 0`
- `ht : B (1, 0) - A (1, 0) = -(b • PhyslibColdAtoms.ZeroMotion.turn ((PhyslibColdAtoms.ZeroMotion.spatial A) (1, 0)))`
- `hb : b ≠ 0`
- `herr : |y - (w - v).2| ≤ ε`
- `hm : ε < |y|`

### `PhyslibColdAtoms.ZeroMotion.overlapping_responses`

For a unit perturbation, two conjugate tilted cores have transverse
responses `1` and `-1`. The same reading of zero fits both if the allowed
absolute error is one.

```lean
theorem PhyslibColdAtoms.ZeroMotion.overlapping_responses :
  ∃ J K,
    K = PhyslibColdAtoms.ZeroMotion.conjugation ∘SL J ∧
      0 < PhyslibColdAtoms.ZeroMotion.jacobian J ∧
        PhyslibColdAtoms.ZeroMotion.jacobian K < 0 ∧
          |0 - (PhyslibColdAtoms.ZeroMotion.response J 1).2| ≤ 1 ∧
            |0 - (PhyslibColdAtoms.ZeroMotion.response K 1).2| ≤ 1
```
