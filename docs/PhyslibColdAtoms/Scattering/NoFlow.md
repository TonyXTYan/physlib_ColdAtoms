# Nothing flows through the core or away to infinity

Module `PhyslibColdAtoms.Scattering.NoFlow`, source [`PhyslibColdAtoms/Scattering/NoFlow.lean`](../../../PhyslibColdAtoms/Scattering/NoFlow.lean).

## Overview

Let `V(r)` have values in a Hilbert space and let `V'' = q V - b J D`, where `J` turns by a right angle. The
flow through the sphere at `r` is `⟪V, J V'⟫`, and between two spheres it changes by `b ∫ ⟪V, D⟫`. If `V` and
`D` are square integrable, `q` is bounded from below and `V` vanishes at the core, then `V'` is square
integrable, and there are spheres close to the core and far out where the flow is as small as you like. So
`∫ ⟪V, D⟫ = 0`. In `RadialFlight` the Hilbert space holds the functions of the time.

## Key results

* `exists_near_small`, `exists_far_small` : spheres with a small flow.
* `exists_vector_slope` : a function with a mean curvature has a slope.
* `integral_inner_eq_zero` : **nothing flows through the core or away to infinity**.

## Hypotheses

The equation holds on average, so `q` may jump. It is locally integrable beyond the core and bounded from
below, which covers `l(l+1)/r²` with a bounded potential.

## A. Three functions of the distance

### `PhyslibColdAtoms.Scattering.exists_far_le`

An integrable function is small somewhere far out.

```lean
theorem PhyslibColdAtoms.Scattering.exists_far_le {F : ℝ → ℝ} {a : ℝ}
  (hF : MeasureTheory.IntegrableOn F (Set.Ioi a) MeasureTheory.volume) {ε : ℝ} (hε : 0 < ε)
  (N : ℝ) : ∃ y, a < y ∧ N < y ∧ F y ≤ ε
```

Hypotheses:

- `hF : MeasureTheory.IntegrableOn F (Set.Ioi a) MeasureTheory.volume`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.exists_far_small`

Somewhere far out both are small.

```lean
theorem PhyslibColdAtoms.Scattering.exists_far_small {κ C : ℝ} {H A G : ℝ → ℝ} (hH0 : ∀ (r : ℝ), 0 ≤ H r)
  (hG0 : ∀ (r : ℝ), 0 ≤ G r) (cA : ContinuousOn A (Set.Ioi κ)) (cG : ContinuousOn G (Set.Ioi κ))
  (hH : ∀ (r : ℝ), κ < r → HasDerivAt H (2 * A r) r)
  (hG : ∀ (x : ℝ), κ < x → ∀ (y : ℝ), x ≤ y → ∫ (r : ℝ) in x..y, G r ≤ A y - A x + C)
  (hHi : MeasureTheory.IntegrableOn H (Set.Ioi κ) MeasureTheory.volume) {ε : ℝ} (hε : 0 < ε)
  (N : ℝ) : ∃ y, κ < y ∧ N < y ∧ H y * G y ≤ ε ^ 2
```

Hypotheses:

- `hH0 : ∀ (r : ℝ), 0 ≤ H r`
- `hG0 : ∀ (r : ℝ), 0 ≤ G r`
- `cA : ContinuousOn A (Set.Ioi κ)`
- `cG : ContinuousOn G (Set.Ioi κ)`
- `hH : ∀ (r : ℝ), κ < r → HasDerivAt H (2 * A r) r`
- `hG : ∀ (x : ℝ), κ < x → ∀ (y : ℝ), x ≤ y → ∫ (r : ℝ) in x..y, G r ≤ A y - A x + C`
- `hHi : MeasureTheory.IntegrableOn H (Set.Ioi κ) MeasureTheory.volume`
- `hε : 0 < ε`

### `PhyslibColdAtoms.Scattering.exists_near_small`

Somewhere close to the core their product is small.

```lean
theorem PhyslibColdAtoms.Scattering.exists_near_small {κ C : ℝ} {H A G : ℝ → ℝ} (hH0 : ∀ (r : ℝ), 0 ≤ H r)
  (hG0 : ∀ (r : ℝ), 0 ≤ G r) (cA : ContinuousOn A (Set.Ioi κ)) (cG : ContinuousOn G (Set.Ioi κ))
  (hH : ∀ (r : ℝ), κ < r → HasDerivAt H (2 * A r) r) (hAG : ∀ (r : ℝ), A r ^ 2 ≤ H r * G r)
  (hG : ∀ (x : ℝ), κ < x → ∀ (y : ℝ), x ≤ y → ∫ (r : ℝ) in x..y, G r ≤ A y - A x + C)
  (h0 : Filter.Tendsto H (nhdsWithin κ (Set.Ioi κ)) (nhds 0)) {ε : ℝ} (hε : 0 < ε) {N : ℝ}
  (hN : κ < N) : ∃ x, κ < x ∧ x < N ∧ H x * G x ≤ ε ^ 2
```

Hypotheses:

- `hH0 : ∀ (r : ℝ), 0 ≤ H r`
- `hG0 : ∀ (r : ℝ), 0 ≤ G r`
- `cA : ContinuousOn A (Set.Ioi κ)`
- `cG : ContinuousOn G (Set.Ioi κ)`
- `hH : ∀ (r : ℝ), κ < r → HasDerivAt H (2 * A r) r`
- `hAG : ∀ (r : ℝ), A r ^ 2 ≤ H r * G r`
- `hG : ∀ (x : ℝ), κ < x → ∀ (y : ℝ), x ≤ y → ∫ (r : ℝ) in x..y, G r ≤ A y - A x + C`
- `h0 : Filter.Tendsto H (nhdsWithin κ (Set.Ioi κ)) (nhds 0)`
- `hε : 0 < ε`
- `hN : κ < N`

## B. Waves with values in a Hilbert space

### `PhyslibColdAtoms.Scattering.sub_eq_integral_of_dominated`

The change of a function that is bounded by an integral is the integral of its slope.

```lean
theorem PhyslibColdAtoms.Scattering.sub_eq_integral_of_dominated {f f' g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
  (hg : IntervalIntegrable g MeasureTheory.volume a b)
  (hd : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → |f y - f x| ≤ ∫ (t : ℝ) in x..y, g t)
  (hf : ∀ᵐ (r : ℝ), r ∈ Set.Icc a b → HasDerivAt f (f' r) r) : f b - f a = ∫ (r : ℝ) in a..b, f' r
```

Hypotheses:

- `hab : a ≤ b`
- `hg : IntervalIntegrable g MeasureTheory.volume a b`
- `hd : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → |f y - f x| ≤ ∫ (t : ℝ) in x..y, g t`
- `hf : ∀ᵐ (r : ℝ), r ∈ Set.Icc a b → HasDerivAt f (f' r) r`

### `PhyslibColdAtoms.Scattering.IsTest.integrable_smul`

```lean
theorem PhyslibColdAtoms.Scattering.IsTest.integrable_smul.{u_2} {F : Type u_2} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {κ : ℝ} {τ : ℝ → ℝ} (h : PhyslibColdAtoms.Scattering.IsTest κ τ) {g : ℝ → F}
  (hg : MeasureTheory.LocallyIntegrableOn g (Set.Ioi κ) MeasureTheory.volume) :
  MeasureTheory.Integrable (fun x => τ x • g x) MeasureTheory.volume
```

Hypotheses:

- `h : PhyslibColdAtoms.Scattering.IsTest κ τ`
- `hg : MeasureTheory.LocallyIntegrableOn g (Set.Ioi κ) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.exists_primitive_vector`

A primitive of a locally integrable function.

```lean
theorem PhyslibColdAtoms.Scattering.exists_primitive_vector.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {κ : ℝ} {g : ℝ → E}
  (hg : MeasureTheory.LocallyIntegrableOn g (Set.Ioi κ) MeasureTheory.volume) :
  ∃ P,
    ContinuousOn P (Set.Ioi κ) ∧
      (∀ᵐ (r : ℝ), κ < r → HasDerivAt P (g r) r) ∧
        ∀ (x : ℝ),
          κ < x →
            ∀ (y : ℝ),
              κ < y →
                IntervalIntegrable g MeasureTheory.volume x y ∧ P y - P x = ∫ (t : ℝ) in x..y, g t
```

Hypotheses:

- `[CompleteSpace E]`
- `hg : MeasureTheory.LocallyIntegrableOn g (Set.Ioi κ) MeasureTheory.volume`

### `PhyslibColdAtoms.Scattering.exists_vector_slope`

**A continuous function with values in a Hilbert space and with the mean curvature `g` has a slope
whose changes are the integrals of `g`.**

```lean
theorem PhyslibColdAtoms.Scattering.exists_vector_slope.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {κ : ℝ} {a g : ℝ → E} (ha : ContinuousOn a (Set.Ioi κ))
  (hg : MeasureTheory.LocallyIntegrableOn g (Set.Ioi κ) MeasureTheory.volume)
  (h0 :
    ∀ (τ : ℝ → ℝ),
      PhyslibColdAtoms.Scattering.IsTest κ τ →
        ∫ (x : ℝ), deriv (deriv τ) x • a x = ∫ (x : ℝ), τ x • g x) :
  ∃ W,
    ContinuousOn W (Set.Ioi κ) ∧
      (∀ (r : ℝ), κ < r → HasDerivAt a (W r) r) ∧
        (∀ᵐ (r : ℝ), κ < r → HasDerivAt W (g r) r) ∧
          ∀ (x : ℝ),
            κ < x →
              ∀ (y : ℝ),
                κ < y →
                  IntervalIntegrable g MeasureTheory.volume x y ∧ W y - W x = ∫ (t : ℝ) in x..y, g t
```

Hypotheses:

- `[CompleteSpace E]`
- `ha : ContinuousOn a (Set.Ioi κ)`
- `hg : MeasureTheory.LocallyIntegrableOn g (Set.Ioi κ) MeasureTheory.volume`
- `h0 : ∀ (τ : ℝ → ℝ), PhyslibColdAtoms.Scattering.IsTest κ τ → ∫ (x : ℝ), deriv (deriv τ) x • a x = ∫ (x : ℝ), τ x • g x`

### `PhyslibColdAtoms.Scattering.integral_inner_eq_zero`

**Nothing flows through the core or away to infinity.** Let `V'' = q V - b J D` on average beyond `κ`,
where `J` turns by a right angle, `q` is bounded from below, `V → 0` at `κ`, and `V` and `D` are square
integrable. Then `∫ ⟪V, D⟫ = 0`. If `D` is the rate of change of `V` this says that `∫ ‖V‖²` stays the
same.

```lean
theorem PhyslibColdAtoms.Scattering.integral_inner_eq_zero.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {κ b B : ℝ} (hb : b ≠ 0) {q : ℝ → ℝ}
  (hq : MeasureTheory.LocallyIntegrableOn q (Set.Ioi κ) MeasureTheory.volume)
  (hB : ∀ (r : ℝ), κ < r → -B ≤ q r) {J : E →L[ℝ] E} (hJ : ∀ (v : E), inner ℝ v (J v) = 0)
  (hJJ : ∀ (v : E), J (J v) = -v) (hJn : ∀ (v : E), ‖J v‖ = ‖v‖) {V D : ℝ → E}
  (hV : ContinuousOn V (Set.Ioi κ)) (hD : ContinuousOn D (Set.Ioi κ))
  (h0 : Filter.Tendsto V (nhdsWithin κ (Set.Ioi κ)) (nhds 0))
  (hV2 : MeasureTheory.IntegrableOn (fun r => ‖V r‖ ^ 2) (Set.Ioi κ) MeasureTheory.volume)
  (hD2 : MeasureTheory.IntegrableOn (fun r => ‖D r‖ ^ 2) (Set.Ioi κ) MeasureTheory.volume)
  (he :
    ∀ (τ : ℝ → ℝ),
      PhyslibColdAtoms.Scattering.IsTest κ τ →
        ∫ (r : ℝ), deriv (deriv τ) r • V r = ∫ (r : ℝ), τ r • (q r • V r - b • J (D r))) :
  ∫ (r : ℝ) in Set.Ioi κ, inner ℝ (V r) (D r) = 0
```

Hypotheses:

- `[CompleteSpace E]`
- `hb : b ≠ 0`
- `hq : MeasureTheory.LocallyIntegrableOn q (Set.Ioi κ) MeasureTheory.volume`
- `hB : ∀ (r : ℝ), κ < r → -B ≤ q r`
- `hJ : ∀ (v : E), inner ℝ v (J v) = 0`
- `hJJ : ∀ (v : E), J (J v) = -v`
- `hJn : ∀ (v : E), ‖J v‖ = ‖v‖`
- `hV : ContinuousOn V (Set.Ioi κ)`
- `hD : ContinuousOn D (Set.Ioi κ)`
- `h0 : Filter.Tendsto V (nhdsWithin κ (Set.Ioi κ)) (nhds 0)`
- `hV2 : MeasureTheory.IntegrableOn (fun r => ‖V r‖ ^ 2) (Set.Ioi κ) MeasureTheory.volume`
- `hD2 : MeasureTheory.IntegrableOn (fun r => ‖D r‖ ^ 2) (Set.Ioi κ) MeasureTheory.volume`
- `he : ∀ (τ : ℝ → ℝ), PhyslibColdAtoms.Scattering.IsTest κ τ → ∫ (r : ℝ), deriv (deriv τ) r • V r = ∫ (r : ℝ), τ r • (q r • V r - b • J (D r))`
