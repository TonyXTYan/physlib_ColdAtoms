# A radial wave known only through its averages solves the radial equation

Module `PhyslibColdAtoms.Scattering.WeakRadial`, source [`PhyslibColdAtoms/Scattering/WeakRadial.lean`](../../../PhyslibColdAtoms/Scattering/WeakRadial.lean).

## Overview

Let `a` be continuous beyond `c` with `∫ a (τ'' - W τ) dr = 0` for every smooth `τ` that is zero
except on a bounded range beyond `c`. Then `a` has an absolutely continuous slope and `a'' = W a` at
almost every distance. Integrating `W a` twice gives a function with the same mean curvature, and a
continuous function without a mean curvature is a straight line.

## Key results

* `IsTest` : the functions `τ`.
* `exists_eq_line` : no mean curvature means a straight line.
* `exists_slope_of_average` : a mean curvature `g` is the curvature.
* `exists_radialSolution` : `a` solves the radial equation.
* `exists_radialSolution_ae` : a function that is only locally integrable agrees with a solution at almost
  every distance.

### `PhyslibColdAtoms.Scattering.IsTest`

A smooth function of the distance that is zero except on a bounded range beyond `c`.

```lean
structure PhyslibColdAtoms.Scattering.IsTest (c : ℝ) (τ : ℝ → ℝ) : Prop
```

Definition:

```lean
structure IsTest (c : ℝ) (τ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ τ
  compact : HasCompactSupport τ
  beyond : tsupport τ ⊆ Ioi c
```

### `PhyslibColdAtoms.Scattering.IsTest.exists_range`

```lean
theorem PhyslibColdAtoms.Scattering.IsTest.exists_range {c : ℝ} {τ : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsTest c τ) : ∃ p q, c < p ∧ p < q ∧ ∀ x ∉ Set.Ioo p q, τ x = 0
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsTest c τ`

### `PhyslibColdAtoms.Scattering.IsTest.of_range`

```lean
theorem PhyslibColdAtoms.Scattering.IsTest.of_range {c : ℝ} {τ : ℝ → ℝ} (hτ : ContDiff ℝ (↑⊤) τ) {p q : ℝ}
  (hp : c < p) (h : ∀ x ∉ Set.Icc p q, τ x = 0) : PhyslibColdAtoms.Scattering.IsTest c τ
```

Hypotheses:

- `hτ : ContDiff ℝ (↑⊤) τ`
- `hp : c < p`
- `h : ∀ x ∉ Set.Icc p q, τ x = 0`

### `PhyslibColdAtoms.Scattering.IsTest.derivative`

```lean
theorem PhyslibColdAtoms.Scattering.IsTest.derivative {c : ℝ} {τ : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsTest c τ) : PhyslibColdAtoms.Scattering.IsTest c (deriv τ)
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsTest c τ`

### `PhyslibColdAtoms.Scattering.IsTest.sub`

```lean
theorem PhyslibColdAtoms.Scattering.IsTest.sub {c : ℝ} {τ φ : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsTest c τ) (h' : PhyslibColdAtoms.Scattering.IsTest c φ) :
  PhyslibColdAtoms.Scattering.IsTest c fun x => τ x - φ x
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsTest c τ`
- `h' : PhyslibColdAtoms.Scattering.IsTest c φ`

### `PhyslibColdAtoms.Scattering.IsTest.const_mul`

```lean
theorem PhyslibColdAtoms.Scattering.IsTest.const_mul {c : ℝ} {τ : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsTest c τ) (a : ℝ) :
  PhyslibColdAtoms.Scattering.IsTest c fun x => a * τ x
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsTest c τ`

### `PhyslibColdAtoms.Scattering.IsTest.hasDerivAt`

```lean
theorem PhyslibColdAtoms.Scattering.IsTest.hasDerivAt {c : ℝ} {τ : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsTest c τ) (x : ℝ) : HasDerivAt τ (deriv τ x) x
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsTest c τ`

### `PhyslibColdAtoms.Scattering.IsTest.integrable_mul`

The product with a locally integrable function is integrable.

```lean
theorem PhyslibColdAtoms.Scattering.IsTest.integrable_mul {c : ℝ} {τ : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsTest c τ) {g : ℝ → ℝ}
  (hg : MeasureTheory.LocallyIntegrableOn g (Set.Ioi c) MeasureTheory.volume) :
  MeasureTheory.Integrable (fun x => g x * τ x) MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsTest c τ`
- `hg : MeasureTheory.LocallyIntegrableOn g (Set.Ioi c) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.IsTest.integrable`

```lean
theorem PhyslibColdAtoms.Scattering.IsTest.integrable {c : ℝ} {τ : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsTest c τ) : MeasureTheory.Integrable τ MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsTest c τ`

### `PhyslibColdAtoms.Scattering.IsTest.integral_mul_eq`

The integral of a product runs over the bounded range alone.

```lean
theorem PhyslibColdAtoms.Scattering.IsTest.integral_mul_eq {τ : ℝ → ℝ} {p q : ℝ} (hpq : p < q)
  (h0 : ∀ x ∉ Set.Ioo p q, τ x = 0) (g : ℝ → ℝ) :
  ∫ (x : ℝ), g x * τ x = ∫ (x : ℝ) in p..q, g x * τ x
```

Hypotheses:

- `hpq : p < q`
- `h0 : ∀ x ∉ Set.Ioo p q, τ x = 0`

### `PhyslibColdAtoms.Scattering.IsTest.exists_primitive`

A test function with the integral zero is the slope of another one.

```lean
theorem PhyslibColdAtoms.Scattering.IsTest.exists_primitive {c : ℝ} {φ : ℝ → ℝ}
  (h : PhyslibColdAtoms.Scattering.IsTest c φ) (h0 : ∫ (x : ℝ), φ x = 0) :
  ∃ τ, PhyslibColdAtoms.Scattering.IsTest c τ ∧ deriv τ = φ
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsTest c φ`
- `h0 : ∫ (x : ℝ), φ x = 0`

### `PhyslibColdAtoms.Scattering.IsTest.exists_one`

```lean
theorem PhyslibColdAtoms.Scattering.IsTest.exists_one (c : ℝ) :
  ∃ ρ, PhyslibColdAtoms.Scattering.IsTest c ρ ∧ ∫ (x : ℝ), ρ x = 1
```

### `PhyslibColdAtoms.Scattering.exists_eq_const_ae`

A function without a mean slope is constant at almost every distance.

```lean
theorem PhyslibColdAtoms.Scattering.exists_eq_const_ae {c : ℝ} {h : ℝ → ℝ}
  (hli : MeasureTheory.LocallyIntegrableOn h (Set.Ioi c) MeasureTheory.volume)
  (h0 :
    ∀ (φ : ℝ → ℝ),
      PhyslibColdAtoms.Scattering.IsTest c φ → ∫ (x : ℝ), φ x = 0 → ∫ (x : ℝ), h x * φ x = 0) :
  ∃ C, ∀ᵐ (r : ℝ), c < r → h r = C
```

Hypotheses:

- `hli : MeasureTheory.LocallyIntegrableOn h (Set.Ioi c) MeasureTheory.volume`
- `h0 : ∀ (φ : ℝ → ℝ), PhyslibColdAtoms.Scattering.IsTest c φ → ∫ (x : ℝ), φ x = 0 → ∫ (x : ℝ), h x * φ x = 0`

### `PhyslibColdAtoms.Scattering.eq_of_ae_eq`

Two continuous functions that agree at almost every distance agree everywhere.

```lean
theorem PhyslibColdAtoms.Scattering.eq_of_ae_eq {c : ℝ} {f f' : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi c))
  (hf' : ContinuousOn f' (Set.Ioi c)) (h0 : ∀ᵐ (r : ℝ), c < r → f r = f' r) {r : ℝ} (hr : c < r) :
  f r = f' r
```

Hypotheses:

- `hf : ContinuousOn f (Set.Ioi c)`
- `hf' : ContinuousOn f' (Set.Ioi c)`
- `h0 : ∀ᵐ (r : ℝ), c < r → f r = f' r`
- `hr : c < r`

### `PhyslibColdAtoms.Scattering.exists_eq_line_ae`

A function without a mean curvature is a straight line at almost every distance.

```lean
theorem PhyslibColdAtoms.Scattering.exists_eq_line_ae {c : ℝ} {h : ℝ → ℝ}
  (hli : MeasureTheory.LocallyIntegrableOn h (Set.Ioi c) MeasureTheory.volume)
  (h0 :
    ∀ (τ : ℝ → ℝ),
      PhyslibColdAtoms.Scattering.IsTest c τ → ∫ (x : ℝ), h x * deriv (deriv τ) x = 0) :
  ∃ A B, ∀ᵐ (r : ℝ), c < r → h r = A + B * r
```

Hypotheses:

- `hli : MeasureTheory.LocallyIntegrableOn h (Set.Ioi c) MeasureTheory.volume`
- `h0 : ∀ (τ : ℝ → ℝ), PhyslibColdAtoms.Scattering.IsTest c τ → ∫ (x : ℝ), h x * deriv (deriv τ) x = 0`

### `PhyslibColdAtoms.Scattering.exists_eq_line`

A continuous function without a mean curvature is a straight line.

```lean
theorem PhyslibColdAtoms.Scattering.exists_eq_line {c : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Ioi c))
  (h0 :
    ∀ (τ : ℝ → ℝ),
      PhyslibColdAtoms.Scattering.IsTest c τ → ∫ (x : ℝ), h x * deriv (deriv τ) x = 0) :
  ∃ A B, ∀ (r : ℝ), c < r → h r = A + B * r
```

Hypotheses:

- `hh : ContinuousOn h (Set.Ioi c)`
- `h0 : ∀ (τ : ℝ → ℝ), PhyslibColdAtoms.Scattering.IsTest c τ → ∫ (x : ℝ), h x * deriv (deriv τ) x = 0`

### `PhyslibColdAtoms.Scattering.exists_curved`

**Every curvature has a function**: for a locally integrable `g` there is a function `Q` with an absolutely
continuous slope `P` and the curvature `g`, also on average.

```lean
theorem PhyslibColdAtoms.Scattering.exists_curved {c : ℝ} {g : ℝ → ℝ}
  (hgi : MeasureTheory.LocallyIntegrableOn g (Set.Ioi c) MeasureTheory.volume) :
  ∃ Q P,
    (∀ (r : ℝ), c < r → HasDerivAt Q (P r) r) ∧
      (∀ (x : ℝ), c < x → ∀ (y : ℝ), c < y → AbsolutelyContinuousOnInterval P x y) ∧
        (∀ᵐ (r : ℝ), c < r → HasDerivAt P (g r) r) ∧
          (∀ (x : ℝ), c < x → ∀ (y : ℝ), c < y → P y - P x = ∫ (t : ℝ) in x..y, g t) ∧
            ∀ (τ : ℝ → ℝ),
              PhyslibColdAtoms.Scattering.IsTest c τ →
                ∫ (x : ℝ), Q x * deriv (deriv τ) x = ∫ (x : ℝ), g x * τ x
```

Hypotheses:

- `hgi : MeasureTheory.LocallyIntegrableOn g (Set.Ioi c) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.exists_slope_of_average_ae`

A function with the mean curvature `g` agrees at almost every distance with one that has a slope whose changes
are the integrals of `g`.

```lean
theorem PhyslibColdAtoms.Scattering.exists_slope_of_average_ae {c : ℝ} {g a : ℝ → ℝ}
  (hai : MeasureTheory.LocallyIntegrableOn a (Set.Ioi c) MeasureTheory.volume)
  (hgi : MeasureTheory.LocallyIntegrableOn g (Set.Ioi c) MeasureTheory.volume)
  (h0 :
    ∀ (τ : ℝ → ℝ),
      PhyslibColdAtoms.Scattering.IsTest c τ →
        ∫ (x : ℝ), a x * deriv (deriv τ) x = ∫ (x : ℝ), g x * τ x) :
  ∃ b b',
    (∀ᵐ (r : ℝ), c < r → a r = b r) ∧
      (∀ (r : ℝ), c < r → HasDerivAt b (b' r) r) ∧
        (∀ (x : ℝ), c < x → ∀ (y : ℝ), c < y → AbsolutelyContinuousOnInterval b' x y) ∧
          (∀ᵐ (r : ℝ), c < r → HasDerivAt b' (g r) r) ∧
            ∀ (x : ℝ), c < x → ∀ (y : ℝ), c < y → b' y - b' x = ∫ (t : ℝ) in x..y, g t
```

Hypotheses:

- `hai : MeasureTheory.LocallyIntegrableOn a (Set.Ioi c) MeasureTheory.volume`
- `hgi : MeasureTheory.LocallyIntegrableOn g (Set.Ioi c) MeasureTheory.volume`
- `h0 : ∀ (τ : ℝ → ℝ), PhyslibColdAtoms.Scattering.IsTest c τ → ∫ (x : ℝ), a x * deriv (deriv τ) x = ∫ (x : ℝ), g x * τ x`

### `PhyslibColdAtoms.Scattering.exists_slope_of_average`

**A continuous function with the mean curvature `g` has a slope whose changes are the integrals of
`g`.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_slope_of_average {c : ℝ} {g a : ℝ → ℝ}
  (ha : ContinuousOn a (Set.Ioi c))
  (hgi : MeasureTheory.LocallyIntegrableOn g (Set.Ioi c) MeasureTheory.volume)
  (h0 :
    ∀ (τ : ℝ → ℝ),
      PhyslibColdAtoms.Scattering.IsTest c τ →
        ∫ (x : ℝ), a x * deriv (deriv τ) x = ∫ (x : ℝ), g x * τ x) :
  ∃ a',
    (∀ (r : ℝ), c < r → HasDerivAt a (a' r) r) ∧
      (∀ (x : ℝ), c < x → ∀ (y : ℝ), c < y → AbsolutelyContinuousOnInterval a' x y) ∧
        (∀ᵐ (r : ℝ), c < r → HasDerivAt a' (g r) r) ∧
          ∀ (x : ℝ), c < x → ∀ (y : ℝ), c < y → a' y - a' x = ∫ (t : ℝ) in x..y, g t
```

Hypotheses:

- `ha : ContinuousOn a (Set.Ioi c)`
- `hgi : MeasureTheory.LocallyIntegrableOn g (Set.Ioi c) MeasureTheory.volume`
- `h0 : ∀ (τ : ℝ → ℝ), PhyslibColdAtoms.Scattering.IsTest c τ → ∫ (x : ℝ), a x * deriv (deriv τ) x = ∫ (x : ℝ), g x * τ x`

### `PhyslibColdAtoms.Scattering.exists_radialSolution`

**A continuous function that solves the radial equation on average solves it.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_radialSolution {c : ℝ} {a W : ℝ → ℝ}
  (ha : ContinuousOn a (Set.Ioi c))
  (hW : MeasureTheory.LocallyIntegrableOn W (Set.Ioi c) MeasureTheory.volume)
  (h0 :
    ∀ (τ : ℝ → ℝ),
      PhyslibColdAtoms.Scattering.IsTest c τ →
        ∫ (x : ℝ), a x * (deriv (deriv τ) x - W x * τ x) = 0) :
  ∃ a', PhyslibColdAtoms.Scattering.RadialSolution W c a a'
```

Hypotheses:

- `ha : ContinuousOn a (Set.Ioi c)`
- `hW : MeasureTheory.LocallyIntegrableOn W (Set.Ioi c) MeasureTheory.volume`
- `h0 : ∀ (τ : ℝ → ℝ), PhyslibColdAtoms.Scattering.IsTest c τ → ∫ (x : ℝ), a x * (deriv (deriv τ) x - W x * τ x) = 0`

### `PhyslibColdAtoms.Scattering.exists_radialSolution_ae`

**A function that solves the radial equation on average agrees with a solution** at almost every distance, also
when it is only locally integrable.

```lean
theorem PhyslibColdAtoms.Scattering.exists_radialSolution_ae {c : ℝ} {a W : ℝ → ℝ}
  (ha : MeasureTheory.LocallyIntegrableOn a (Set.Ioi c) MeasureTheory.volume)
  (hW : MeasureTheory.LocallyIntegrableOn (fun x => W x * a x) (Set.Ioi c) MeasureTheory.volume)
  (h0 :
    ∀ (τ : ℝ → ℝ),
      PhyslibColdAtoms.Scattering.IsTest c τ →
        ∫ (x : ℝ), a x * (deriv (deriv τ) x - W x * τ x) = 0) :
  ∃ b b', (∀ᵐ (r : ℝ), c < r → a r = b r) ∧ PhyslibColdAtoms.Scattering.RadialSolution W c b b'
```

Hypotheses:

- `ha : MeasureTheory.LocallyIntegrableOn a (Set.Ioi c) MeasureTheory.volume`
- `hW : MeasureTheory.LocallyIntegrableOn (fun x => W x * a x) (Set.Ioi c) MeasureTheory.volume`
- `h0 : ∀ (τ : ℝ → ℝ), PhyslibColdAtoms.Scattering.IsTest c τ → ∫ (x : ℝ), a x * (deriv (deriv τ) x - W x * τ x) = 0`
